-- Prove2me | solution 1 for GlobalTheory.T.prime_of_ringOn_eq_nonunits_at_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T11:16:47.811156+00:00
-- url     : https://prove2.me/submissions/048da658-27ce-40a1-9aca-7c082ad9da92

import Mathlib
import Definitions.hex_c1.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeOfRingOnEqNonunitsAtPoint
import Definitions.hex_b6.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabRange
import Definitions.hex_9b.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeOfRingOnEqNonunitsAtPointStatement
import Theorems.hex_ec.hex_5c.Thm_GlobalTheory_Poinc_prime_eq_nonunits_at_point


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Points RatModel
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] (M : RatModel o Ω) (U : M.Z.Opens), IsAffineOpen U → (U : Set M.Z).Nonempty → ∀ P : Ideal (M.ringOn (U : Set M.Z)), P.IsPrime → ∃ z ∈ U, ∀ a : M.ringOn (U : Set M.Z), a ∈ P ↔ ((a : Ω) = 0 ∨ (a : Ω)⁻¹ ∉ M.O z) := by
  first | exact @GlobalTheory.Poinc.prime_eq_nonunits_at_point | exact GlobalTheory.Poinc.prime_eq_nonunits_at_point | (intros; apply GlobalTheory.Poinc.prime_eq_nonunits_at_point <;> assumption)
end _root_.GlobalTheory.T
