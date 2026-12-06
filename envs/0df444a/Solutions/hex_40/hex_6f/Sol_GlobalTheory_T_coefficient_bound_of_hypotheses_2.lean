-- Prove2me | solution 2 for GlobalTheory.T.coefficient_bound_of_hypotheses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:24:46.984159+00:00
-- url     : https://prove2.me/submissions/a66f955e-1e3c-48e0-aa2c-eb4973fe038c

import Mathlib
import Definitions.hex_4b.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefficientBoundOfHyp
import Mathlib
import Definitions.hex_a2.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceSzNonneg
import Definitions.hex_b4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefficientBoundOfPublishedInputsStatement
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_06.hex_e1.Thm_GlobalTheory_ArchTens_VolSize_coefK
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SumSize GlobalTheory.RowClaim GlobalTheory.ArchTens
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.FunPr.Hypotheses₂ → BigC fun _ ch C _ => CoefAt ch C := by
  first | exact @GlobalTheory.ArchTens.VolSize.coefK | exact GlobalTheory.ArchTens.VolSize.coefK | (intros; apply GlobalTheory.ArchTens.VolSize.coefK <;> assumption)
end _root_.GlobalTheory.T
