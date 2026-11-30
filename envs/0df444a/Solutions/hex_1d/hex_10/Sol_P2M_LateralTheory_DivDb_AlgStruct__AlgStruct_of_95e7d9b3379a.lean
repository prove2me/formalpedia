-- Prove2me | solution 1 for P2M_LateralTheory_DivDb_AlgStruct__AlgStruct_of_95e7d9b3379a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:55:50.198488+00:00
-- url     : https://prove2.me/submissions/ad7ae786-87c5-4ae3-bd58-890eaeabc0d0

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_e8.hex_1b.Def_Development_EtaleCohomology_DivisorCycles_AlgStruct2
import Theorems.hex_e7.hex_02.Thm_P2M_LateralTheory_DivDb_AlgStruct__S_of_mem_226f39c52f73

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb
open LateralTheory.DivDb.AlgStruct₂
variable {C : Type} [Field C] {N n : ℕ} {p : Fin n → Mat C N}
variable {g : Submodule C (Mat C N)}
namespace LateralTheory.DivDb.AlgStruct₂
theorem _root_.solution : AlgStruct := by
  intro C _ N n p g hp hbr hoff hdiag a ha
  have hle : Algebra.adjoin C (g : Set (Mat C N)) ≤ Sa hp hbr hdiag :=
    Algebra.adjoin_le fun Y hY => S_of_mem hp hoff hdiag hY
  exact hle ha
end LateralTheory.DivDb.AlgStruct₂
