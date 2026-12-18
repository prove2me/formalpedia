-- Prove2me | solution 1 for GlobalTheory.T.norm_big_of_nonvanishing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T04:13:51.977194+00:00
-- url     : https://prove2.me/submissions/80b56ead-9beb-427e-b012-332e624e702e

import Mathlib
import Definitions.hex_74.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormBigOfNonvanishing
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_a3.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormBigOfNonvanishingStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_80.hex_b5.Thm_GlobalTheory_NormBigProof_normBig


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SqTop
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.FunPr.Hypotheses₂ → (∀ D, GlobalTheory.NormSum.Inp D) → LNe → NormBig := by
  first | exact @GlobalTheory.NormBigProof.normBig | exact GlobalTheory.NormBigProof.normBig | (intros; apply GlobalTheory.NormBigProof.normBig <;> assumption)
end _root_.GlobalTheory.T
