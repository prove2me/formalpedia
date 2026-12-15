-- Prove2me | solution 1 for BrownOzawa41.Regular.equivariant
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:46:36.293906+00:00
-- url     : https://prove2.me/submissions/3451127e-e7f8-4574-95d3-9aa435600cba

import Mathlib.Algebra.SkewMonoidAlgebra.Basic
import Mathlib.Algebra.SkewMonoidAlgebra.Lift
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.lpHolder
import Definitions.hex_44.hex_bc.Def_BrownOzawa_BrownOzawa419

section
noncomputable section
namespace BrownOzawa41.MatrixTest
open scoped CStarAlgebra
open CStarMatrix

variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  {n : Type*} [Fintype n] [DecidableEq n]

end BrownOzawa41.MatrixTest
end

noncomputable section
namespace BrownOzawa41.Regular
open scoped Classical InnerProductSpace CStarAlgebra
open SkewMonoidAlgebra ContinuousLinearMap
variable {G A H : Type*} [Group G] [CStarAlgebra A] [MulSemiringAction G A]
  [SMulCommClass G ℂ A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable [StarAction G A]

variable (ρ : A →⋆ₐ[ℂ] Op H)

end BrownOzawa41.Regular
end

noncomputable section
namespace BrownOzawa41.Regular
open scoped Classical InnerProductSpace CStarAlgebra
open SkewMonoidAlgebra ContinuousLinearMap
variable {G A H : Type*} [Group G] [CStarAlgebra A] [MulSemiringAction G A]
  [SMulCommClass G ℂ A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [StarAction G A]
variable (ρ : A →⋆ₐ[ℂ] Op H)

end BrownOzawa41.Regular
end

noncomputable section
namespace BrownOzawa41.Regular
open scoped Classical InnerProductSpace CStarAlgebra
open SkewMonoidAlgebra ContinuousLinearMap
variable {G A H : Type*} [Group G] [CStarAlgebra A] [MulSemiringAction G A]
  [SMulCommClass G ℂ A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [StarAction G A]
variable (ρ : A →⋆ₐ[ℂ] Op H)
variable (hρ : Function.Injective ρ)

end BrownOzawa41.Regular
end

noncomputable section
namespace BrownOzawa41.Regular
open scoped Classical InnerProductSpace CStarAlgebra
open SkewMonoidAlgebra ContinuousLinearMap
variable {G A H : Type*} [Group G] [CStarAlgebra A] [MulSemiringAction G A]
  [SMulCommClass G ℂ A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [StarAction G A]
variable (ρ : A →⋆ₐ[ℂ] Op H)
variable (hρ : Function.Injective ρ)

variable [PartialOrder A] [StarOrderedRing A]

end BrownOzawa41.Regular
end

noncomputable section
namespace BrownOzawa41.Regular
open scoped Classical InnerProductSpace CStarAlgebra
open SkewMonoidAlgebra ContinuousLinearMap
variable {G A H : Type*} [Group G] [CStarAlgebra A] [MulSemiringAction G A]
  [SMulCommClass G ℂ A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [StarAction G A]
variable (ρ : A →⋆ₐ[ℂ] Op H)
variable (hρ : Function.Injective ρ)

theorem star_unitaryAt (g : G) : star (unitaryAt ρ g) = unitaryAt ρ g⁻¹ := by
  have e : embed ρ (adj (single g 1)) = star (embed ρ (single g 1)) :=
    Subtype.ext (adjoint ρ _)
  simpa [unitaryAt] using e.symm

theorem expectation_embed (x : SkewMonoidAlgebra A G) :
    expectation (G := G) ρ hρ (embed ρ x) = x.coeff 1 := fourier_embed ρ hρ 1 x

variable [PartialOrder A] [StarOrderedRing A]

set_option maxHeartbeats 1500000

include hρ

end BrownOzawa41.Regular
end
end

open BrownOzawa41
open BrownOzawa41.Regular
open scoped Classical InnerProductSpace CStarAlgebra
open SkewMonoidAlgebra ContinuousLinearMap
variable {G A H : Type*} [Group G] [CStarAlgebra A] [MulSemiringAction G A]
  [SMulCommClass G ℂ A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [StarAction G A]
variable (ρ : A →⋆ₐ[ℂ] Op H)
variable (hρ : Function.Injective ρ)
theorem solution (x : Cross ρ G) (g : G) :
    expectation (G := G) ρ hρ (unitaryAt ρ g * x * star (unitaryAt ρ g)) =
    g • expectation (G := G) ρ hρ x := by
  refine (dense (G := G) ρ).induction_on x (isClosed_eq ((expectation (G := G) ρ hρ).continuous.comp
    ((continuous_const.mul continuous_id).mul continuous_const))
    ((map_continuous (act (A := A) g)).comp (expectation (G := G) ρ hρ).continuous)) ?_
  intro y
  rw [star_unitaryAt, unitaryAt, unitaryAt, ← map_mul, ← map_mul,
      expectation_embed, expectation_embed]
  simp
