-- Prove2me | solution 1 for GlobalTheory.NormLevelCompare.ideleNorm_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:04:39.106672+00:00
-- url     : https://prove2.me/submissions/bf1fe352-0b25-4e8a-9f84-bacc2d4d6581

import Mathlib
import Definitions.hex_bb.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_AdelicScalarMultiplier
import Definitions.hex_2b.hex_bf.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_IdeleNormTraceForm
import Definitions.hex_c4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdeleEquivOfLocal
import Theorems.hex_89.hex_ba.Thm_GlobalTheory_NormLevelCompare_exists_adele_equiv
import Theorems.hex_8a.hex_3d.Thm_GlobalTheory_NormLevelCompare_ideleClauses_iff
import Theorems.hex_cd.hex_fd.Thm_GlobalTheory_NormLevelCompare_quad_iff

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
theorem _root_.solution : IndefiniteRowSideFullHecke.IdeleNormTraceForm.IdeleNormScale ↔ IndefiniteRowSideFullHecke.AdelicScalarMultiplier.IdeleNormStatement := by
  obtain ⟨e, he⟩ := exists_adele_equiv
  exact ⟨fun H K _ _ d δ hK => (ideleClauses_iff e he).1 (H d K δ ((quad_iff d K δ).2 hK)),
    fun H d K _ _ δ hK => (ideleClauses_iff e he).2 (H K d δ ((quad_iff d K δ).1 hK))⟩
end GlobalTheory.NormLevelCompare
