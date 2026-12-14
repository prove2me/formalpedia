-- Prove2me | solution 1 for BrownOzawa.exists_cp_iff_hat_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-14T22:15:00.716947+00:00
-- url     : https://prove2.me/submissions/d6c8c8ae-0989-43a3-bff9-43c39448840f

import Definitions.hex_6f.hex_87.Def_BrownOzawa_IntoMatrices
import Theorems.hex_ce.hex_51.Thm_BrownOzawa_cstarMatrix_nonneg_iff
import Definitions.hex_e5.hex_c1.Def_BrownOzawa_Choi
import Mathlib

/-!
# Completely positive maps into matrix algebras (Brown–Ozawa, Proposition 1.5.14)

For a linear map `φ : A → Mₙ(ℂ)` define the functional `φ̂ : Mₙ(A) → ℂ`,
`φ̂([aᵢⱼ]) = ∑ᵢⱼ φ(aᵢⱼ)ᵢⱼ`. Then `φ` is completely positive iff `φ̂` is positive
(`BrownOzawa.exists_cp_iff_hat_nonneg`).

The book's proof of the "if" direction uses the GNS representation of `φ̂`. The proof here is
algebraic. A matrix `X ∈ Mₖ(Mₙ(ℂ))` is positive iff `∑ v̄ₚᵢ (Xₚq)ᵢⱼ v_qj ≥ 0` for all vectors `v`
(`BrownOzawa.cstarMatrix_nonneg_iff`, through `Mₖ(Mₙ(ℂ)) ≅ M_{k×n}(ℂ)`). For `M = s⋆s ∈ Mₖ(A)`
that sum for `φₖ(M)` equals `φ̂(Y)` with `Y = ∑ₗ [tₗᵢ⋆ tₗⱼ]ᵢⱼ ≥ 0`, `tₗᵢ = ∑ₚ vₚᵢ sₗₚ`.
-/

open scoped CStarAlgebra ComplexOrder MatrixOrder

noncomputable section

namespace BrownOzawa

variable {k n : Type*} [Fintype k] [DecidableEq k] [Fintype n] [DecidableEq n]

/-! ### `Mₖ(Mₙ(ℂ)) ≅ M_{k×n}(ℂ)` as ordered ⋆-rings -/







/-! ### The functional `φ̂` -/

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]



lemma hat_apply (φ : A →ₗ[ℂ] CStarMatrix n n ℂ) (a : CStarMatrix n n A) :
    hat φ a = ∑ i, ∑ j, φ (a i j) i j := rfl

/-- The computation behind the "if" direction. -/
lemma sum_map_star_mul_self_eq (φ : A →ₗ[ℂ] CStarMatrix n n ℂ) {k : Type*} [Fintype k]
    (s : CStarMatrix k k A) (v : k → n → ℂ) :
    ∑ p, ∑ q, ∑ i, ∑ j, star (v p i) * (star s * s).map φ p q i j * v q j =
      hat φ (∑ l, rankOne fun i => ∑ p, v p i • s l p) := by
  simp only [hat_apply, CStarMatrix.sum_apply', rankOne_apply, CStarMatrix.map_apply,
    CStarMatrix.mul_apply, CStarMatrix.star_apply, star_sum, star_smul, Finset.sum_mul,
    Finset.mul_sum, smul_mul_smul_comm, map_sum, map_smul, Finset.sum_mul, CStarMatrix.sum_apply']
  simp only [← Fintype.sum_prod_type']
  let e : k × k × n × n × k ≃ k × n × n × k × k :=
    { toFun := fun x => (x.2.2.2.2, x.2.2.1, x.2.2.2.1, x.2.1, x.1)
      invFun := fun y => (y.2.2.2.2, y.2.2.2.1, y.2.1, y.2.2.1, y.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine Fintype.sum_equiv e _ _ fun x => ?_
  change _ = (star (v x.1 x.2.2.1) * v x.2.1 x.2.2.2.1) *
    φ (star (s x.2.2.2.2 x.1) * s x.2.2.2.2 x.2.1) x.2.2.1 x.2.2.2.1
  ring

end BrownOzawa
end

/-!
# Completely positive maps into matrix algebras (Brown–Ozawa, Proposition 1.5.14)

For a linear map `φ : A → Mₙ(ℂ)` define the functional `φ̂ : Mₙ(A) → ℂ`,
`φ̂([aᵢⱼ]) = ∑ᵢⱼ φ(aᵢⱼ)ᵢⱼ`. Then `φ` is completely positive iff `φ̂` is positive
(`BrownOzawa.exists_cp_iff_hat_nonneg`).

The book's proof of the "if" direction uses the GNS representation of `φ̂`. The proof here is
algebraic. A matrix `X ∈ Mₖ(Mₙ(ℂ))` is positive iff `∑ v̄ₚᵢ (Xₚq)ᵢⱼ v_qj ≥ 0` for all vectors `v`
(`BrownOzawa.cstarMatrix_nonneg_iff`, through `Mₖ(Mₙ(ℂ)) ≅ M_{k×n}(ℂ)`). For `M = s⋆s ∈ Mₖ(A)`
that sum for `φₖ(M)` equals `φ̂(Y)` with `Y = ∑ₗ [tₗᵢ⋆ tₗⱼ]ᵢⱼ ≥ 0`, `tₗᵢ = ∑ₚ vₚᵢ sₗₚ`.
-/

open scoped CStarAlgebra ComplexOrder MatrixOrder

noncomputable section

section
open BrownOzawa

variable {k n : Type*} [Fintype k] [DecidableEq k] [Fintype n] [DecidableEq n]

/-! ### `Mₖ(Mₙ(ℂ)) ≅ M_{k×n}(ℂ)` as ordered ⋆-rings -/

/-! ### The functional `φ̂` -/

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
theorem solution (φ : A →ₗ[ℂ] CStarMatrix n n ℂ) :
    (∃ ψ : A →CP CStarMatrix n n ℂ, ψ.toLinearMap = φ) ↔
      ∀ a : CStarMatrix n n A, 0 ≤ a → 0 ≤ hat φ a := by
  constructor
  · rintro ⟨ψ, rfl⟩ a ha
    have h := (cstarMatrix_nonneg_iff _).mp (ψ.map_cstarMatrix_nonneg a ha)
      (fun p i => if p = i then 1 else 0)
    convert h using 1
    simp [hat_apply, CStarMatrix.map_apply]
    rfl
  · intro h
    refine ⟨{ toLinearMap := φ, map_cstarMatrix_nonneg' := fun k M hM => ?_ }, rfl⟩
    rw [StarOrderedRing.nonneg_iff] at hM
    induction hM using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨s, rfl⟩ := hx
      refine (cstarMatrix_nonneg_iff _).mpr fun v => ?_
      change 0 ≤ ∑ p, ∑ q, ∑ i, ∑ j, star (v p i) * (star s * s).map φ p q i j * v q j
      rw [sum_map_star_mul_self_eq]
      exact h _ (Finset.sum_nonneg fun l _ => rankOne_nonneg _)
    | zero =>
      have : (0 : CStarMatrix (Fin k) (Fin k) A).map φ = 0 :=
        CStarMatrix.ext fun i j => map_zero φ
      change 0 ≤ (0 : CStarMatrix (Fin k) (Fin k) A).map φ
      rw [this]
    | add x y _ _ hx hy =>
      have : (x + y).map φ = x.map φ + y.map φ :=
        CStarMatrix.ext fun i j => map_add φ (x i j) (y i j)
      change 0 ≤ (x + y).map φ
      rw [this]
      exact add_nonneg hx hy
