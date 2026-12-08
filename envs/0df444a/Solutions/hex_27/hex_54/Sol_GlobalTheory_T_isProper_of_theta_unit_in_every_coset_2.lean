-- Prove2me | solution 2 for GlobalTheory.T.isProper_of_theta_unit_in_every_coset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T00:37:50.732599+00:00
-- url     : https://prove2.me/submissions/f5ffe1fe-2448-447d-b607-29e4105be2a4

import Mathlib
import Definitions.hex_87.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsProperOfThetaUnitInEveryCoset
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_2d.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsProperOfThetaUnitInEveryCosetStatement
import Theorems.hex_37.hex_68.Thm_GlobalTheory_CosetGood_isProper_of_unit_in_cosets


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : HV → Laws6 → GlobalTheory.LN.UDvrSt → GlobalTheory.LN.HomExtSt → ThetaPtDeterminesSt → EndDeterminedOnTorsionSt → ThetaUnifAV → AllD fun D => ∀ (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [CharZero C] (o : Full D C) (M : Mdl o) (n j : ℕ), n.Prime → Odd n → ‖(n : C)‖ = 1 → 2 ≤ j → ∀ v, o.Theta (n ^ j) v → (∀ x, ‖v x‖ ≤ 1) → (∀ x, ∃ h, ‖v (x + n ^ (j - 1) • h)‖ = 1) → IsProper M.t.G.hom := by
  first | exact @GlobalTheory.CosetGood.isProper_of_unit_in_cosets | exact GlobalTheory.CosetGood.isProper_of_unit_in_cosets | (intros; apply GlobalTheory.CosetGood.isProper_of_unit_in_cosets <;> assumption)
end _root_.GlobalTheory.T
