-- Prove2me | solution 1 for GlobalTheory.T.hodgeLineMultiple_le_familyThreshold
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:52:21.535951+00:00
-- url     : https://prove2.me/submissions/2d015623-61bc-48e4-9ed3-e9a8f3c68d5c

import Mathlib
import Definitions.hex_32.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeLineMultipleLeFamilyThreshold
import Definitions.hex_f0.hex_a9.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SingleIndexPlacesAreTwisted
import Definitions.hex_52.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeLineMultipleLeFamilyThresholdStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first
import Theorems.hex_30.hex_7d.Thm_GlobalTheory_HodgeMultNum_hodgeMult_le_TO


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.BigTop GlobalTheory.BigOn
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Closed FamHyp fun Fm _ => ∃ x0 : ℝ, ∀ (x : ℝ) (hx : Fm.x1 < x), x0 ≤ x → ∀ ι : Fm.Ix x, 2 * (Fm.D x ι).R.r + 50 * (Fm.D x ι).R.r ^ 2 * ((Fm.D x ι).R.f * ((Fm.D x ι).R.r * (Fm.D x ι).R.r / 4)) + 2 ≤ (Fm.parT x hx ι).TO := by
  first | exact @GlobalTheory.HodgeMultNum.hodgeMult_le_TO | exact GlobalTheory.HodgeMultNum.hodgeMult_le_TO | (intros; apply GlobalTheory.HodgeMultNum.hodgeMult_le_TO <;> assumption)
end _root_.GlobalTheory.T
