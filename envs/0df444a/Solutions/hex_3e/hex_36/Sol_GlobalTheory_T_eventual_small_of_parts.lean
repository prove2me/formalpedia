-- Prove2me | solution 1 for GlobalTheory.T.eventual_small_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T21:01:52.806544+00:00
-- url     : https://prove2.me/submissions/23653cfc-3708-4a49-8d2d-24eff8089392

import Mathlib
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventualSmallOfParts
import Definitions.hex_55.hex_51.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BaseRankDimension
import Definitions.hex_79.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventualSmallOfPartsStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first
import Theorems.hex_7d.hex_75.Thm_GlobalTheory_Fc_Ind_small_along


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Fc GlobalTheory.Fc.Ind
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (𝒜 : FamClass) (σ : RawSel Part 𝒜), AtAll PSeeEx 𝒜 σ → AtAll PPA 𝒜 σ → EvWC (fun _ => True) Small 𝒜 σ := by
  first | exact @GlobalTheory.Fc.Ind.small_along | exact GlobalTheory.Fc.Ind.small_along | (intros; apply GlobalTheory.Fc.Ind.small_along <;> assumption)
end _root_.GlobalTheory.T
