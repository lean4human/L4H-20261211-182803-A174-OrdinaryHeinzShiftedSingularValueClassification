import Mathlib

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (hn : 3 ≤ n),
    let singularValue (X : Matrix (Fin n) (Fin n) ℂ) (i : ℕ)
        (hi : i < Fintype.card (Fin n)) : ℝ :=
      Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self X).eigenvalues₀ ⟨i, hi⟩)
    let admissible : Set ℝ :=
      {t | t ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∀ (A B : Matrix (Fin n) (Fin n) ℂ), A.PosSemidef → B.PosSemidef →
          let heinz :=
            CFC.rpow A t * CFC.rpow B (1 - t) +
              CFC.rpow A (1 - t) * CFC.rpow B t
          singularValue heinz 2 (by rw [Fintype.card_fin]; omega) ≤
            singularValue (A + B) 1 (by rw [Fintype.card_fin]; omega)}
    admissible = Set.Ioo (0 : ℝ) 1
