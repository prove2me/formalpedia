-- Prove2me | solution 1 for BrownOzawa.exists_cp_iff_choi_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-14T22:09:20.145227+00:00
-- url     : https://prove2.me/submissions/9ef90394-100b-4070-ad0a-8d13d77816a3

import Definitions.hex_e5.hex_c1.Def_BrownOzawa_Choi
import Definitions.hex_4a.hex_cc.Def_BrownOzawa_Stinespring
import Mathlib

/-!
# Completely positive maps on matrix algebras (Brown–Ozawa, Proposition 1.5.12)

A linear map `φ : Mₙ(ℂ) → A` into a C⋆-algebra is completely positive if and only if its Choi
matrix `[φ(e i j)]` is positive in `Mₙ(A)`. Equivalently, `φ ↦ [φ(e i j)]` is a bijection between
completely positive maps `Mₙ(ℂ) → A` and positive elements of `Mₙ(A)` (`BrownOzawa.choiEquiv`).
Example 1.5.13 is `BrownOzawa.isCompletelyPositive_ofChoi_mul_star`.

## Proof

The book takes a square root `[bᵢⱼ]` of the Choi matrix and a faithful representation of `A`,
and writes `φ` as a Stinespring dilation. Here the proof is algebraic and needs no representation.
The positive cones of `Mₙ(A)` and `Mₖ(Mₙ(ℂ))` are generated, as additive monoids, by the elements
`b⋆b` and `s⋆s`. For such generators,

  `φₖ(s⋆s) = ∑_{l,r,m} [c_{lrm}(p)⋆ c_{lrm}(q)]_{p,q}`, with `c_{lrm}(p) = ∑ᵢ (s_{lp})_{ri} b_{mi}`,

a sum of matrices `[c(p)⋆c(q)]`, each of which is `R⋆R` for a matrix `R` with one nonzero row.
-/

open scoped CStarAlgebra ComplexOrder

noncomputable section

namespace BrownOzawa

/-! ### Generalities on `CStarMatrix` -/









variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Matrix units and the Choi matrix -/



lemma matrixUnit_apply (i j p q : n) :
    matrixUnit i j p q = if i = p ∧ j = q then 1 else 0 := by
  simp [matrixUnit, CStarMatrix.ofMatrix_apply, Matrix.single_apply]

lemma eq_sum_matrixUnit (T : CStarMatrix n n ℂ) : T = ∑ i, ∑ j, T i j • matrixUnit i j := by
  ext p q
  simp only [CStarMatrix.sum_apply']
  change T p q = ∑ i, ∑ j, T i j * matrixUnit i j p q
  simp [matrixUnit_apply, ite_and, Finset.sum_ite_eq']







@[simp]
lemma ofChoi_choi (φ : CStarMatrix n n ℂ →ₗ[ℂ] A) : ofChoi (choi φ) = φ := by
  refine LinearMap.ext fun T => ?_
  conv_rhs => rw [eq_sum_matrixUnit T]
  simp [ofChoi_apply, choi, map_sum, map_smul]





/-! ### Complete positivity -/









lemma matrixUnits_nonneg : 0 ≤ (matrixUnits : CStarMatrix n n (CStarMatrix n n ℂ)) := by
  rcases isEmpty_or_nonempty n with hn | ⟨⟨i₀⟩⟩
  · have : (matrixUnits : CStarMatrix n n (CStarMatrix n n ℂ)) = 0 :=
      CStarMatrix.ext fun i => (IsEmpty.false i).elim
    rw [this]
  have : (matrixUnits : CStarMatrix n n (CStarMatrix n n ℂ)) =
      rankOne fun p => matrixUnit i₀ p := by
    refine CStarMatrix.ext fun p q => CStarMatrix.ext fun x y => ?_
    rw [rankOne_apply, CStarMatrix.mul_apply]
    simp only [CStarMatrix.star_apply]
    change matrixUnit p q x y = _
    simp only [matrixUnit_apply]
    simp [ite_and]
    split_ifs <;> simp_all
  rw [this]
  exact rankOne_nonneg _



/-- The Choi matrix of a completely positive map is positive. -/
theorem choi_nonneg (ψ : CStarMatrix n n ℂ →CP A) : 0 ≤ choi ψ.toLinearMap := by
  have h := ψ.map_cstarMatrix_nonneg _ (matrixUnits_nonneg (n := n))
  convert h using 1
  exact CStarMatrix.ext fun i j => rfl

end BrownOzawa
end

/-!
# Completely positive maps on matrix algebras (Brown–Ozawa, Proposition 1.5.12)

A linear map `φ : Mₙ(ℂ) → A` into a C⋆-algebra is completely positive if and only if its Choi
matrix `[φ(e i j)]` is positive in `Mₙ(A)`. Equivalently, `φ ↦ [φ(e i j)]` is a bijection between
completely positive maps `Mₙ(ℂ) → A` and positive elements of `Mₙ(A)` (`BrownOzawa.choiEquiv`).
Example 1.5.13 is `BrownOzawa.isCompletelyPositive_ofChoi_mul_star`.

## Proof

The book takes a square root `[bᵢⱼ]` of the Choi matrix and a faithful representation of `A`,
and writes `φ` as a Stinespring dilation. Here the proof is algebraic and needs no representation.
The positive cones of `Mₙ(A)` and `Mₖ(Mₙ(ℂ))` are generated, as additive monoids, by the elements
`b⋆b` and `s⋆s`. For such generators,

  `φₖ(s⋆s) = ∑_{l,r,m} [c_{lrm}(p)⋆ c_{lrm}(q)]_{p,q}`, with `c_{lrm}(p) = ∑ᵢ (s_{lp})_{ri} b_{mi}`,

a sum of matrices `[c(p)⋆c(q)]`, each of which is `R⋆R` for a matrix `R` with one nonzero row.
-/

open scoped CStarAlgebra ComplexOrder

noncomputable section

section
open BrownOzawa

/-! ### Generalities on `CStarMatrix` -/

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Matrix units and the Choi matrix -/

/-! ### Complete positivity -/
theorem solution (φ : CStarMatrix n n ℂ →ₗ[ℂ] A) :
    (∃ ψ : CStarMatrix n n ℂ →CP A, ψ.toLinearMap = φ) ↔ 0 ≤ choi φ := by
  refine ⟨fun ⟨ψ, hψ⟩ => hψ ▸ choi_nonneg ψ, fun h => ⟨ofChoiCP (choi φ) h, ?_⟩⟩
  exact ofChoi_choi φ
