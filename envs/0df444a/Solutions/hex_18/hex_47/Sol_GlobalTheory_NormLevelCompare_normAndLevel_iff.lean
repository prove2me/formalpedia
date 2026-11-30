-- Prove2me | solution 1 for GlobalTheory.NormLevelCompare.normAndLevel_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:14:21.996371+00:00
-- url     : https://prove2.me/submissions/09929f8f-5d5c-499f-88ef-86e1812abdab

import Mathlib
import Definitions.hex_bb.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_AdelicScalarMultiplier
import Definitions.hex_2b.hex_bf.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_IdeleNormTraceForm
import Definitions.hex_c4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdeleEquivOfLocal
import Theorems.hex_21.hex_b8.Thm_GlobalTheory_NormLevelCompare_ideleNorm_iff
import Theorems.hex_9e.hex_f2.Thm_GlobalTheory_NormLevelCompare_levelGroup_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.NormLevelCompare
namespace GlobalTheory.NormLevelCompare
theorem _root_.solution : IndefiniteRowSideFullHecke.IdeleNormTraceForm.NormAndLevel ↔ IndefiniteRowSideFullHecke.AdelicScalarMultiplier.Statement :=
  and_congr ideleNorm_iff levelGroup_iff
end GlobalTheory.NormLevelCompare
