-- Prove2me | solution 1 for GlobalTheory.LKCountComm.relIndex_triple_inf_ne_zero_of_relIndex_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:40:32.099671+00:00
-- url     : https://prove2.me/submissions/1f30e5a4-ea12-4c68-98fb-c72b89687360

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_13.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOpenCompact
import Definitions.hex_39.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolEqIdxRatio
import Definitions.hex_d1.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KottwitzPointCountOneClassCommensurable
import Theorems.hex_58.hex_b0.Thm_GlobalTheory_FunObj_relIndex_inf_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.LKCountComm
variable {G : Type} [Group G]
namespace GlobalTheory.LKCountComm
theorem _root_.solution {U V W : Subgroup G} (hV : V.relIndex U ≠ 0) (hW : W.relIndex U ≠ 0) :
    (U ⊓ V ⊓ W).relIndex U ≠ 0 := by
  rw [inf_assoc, Subgroup.inf_relIndex_left]
  exact Subgroup.relIndex_inf_ne_zero hV hW
end GlobalTheory.LKCountComm
