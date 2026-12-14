-- Prove2me | solution 1 for BrownOzawa.isCompletelyPositive_ofChoi_mul_star
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-14T22:10:20.707553+00:00
-- url     : https://prove2.me/submissions/513e0765-e595-47b8-a2de-fa3250f4c598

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



















/-! ### Complete positivity -/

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
theorem solution (c : n → A) :
    IsCompletelyPositive (ofChoi (CStarMatrix.ofMatrix fun i j => c i * star (c j))) := by
  refine isCompletelyPositive_ofChoi_of_nonneg ?_
  have e : (rankOne fun i => star (c i)) = CStarMatrix.ofMatrix (fun i j => c i * star (c j)) :=
    CStarMatrix.ext fun p q => by simp [rankOne_apply]; rfl
  exact e ▸ rankOne_nonneg _
