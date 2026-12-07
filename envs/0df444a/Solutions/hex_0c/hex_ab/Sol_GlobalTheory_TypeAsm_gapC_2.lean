-- Prove2me | solution 2 for GlobalTheory.TypeAsm.gapC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:44:24.140767+00:00
-- url     : https://prove2.me/submissions/cf40d3e1-9c84-46a9-b707-bb79e0359982

import Mathlib
import Definitions.hex_9c.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ConstC
import Definitions.hex_86.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ThmSOwn
import Definitions.hex_f7.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GapHypothesisOfLargenessConstantGe
import Theorems.hex_38.hex_8c.Thm_GlobalTheory_TypeAsm_gap_hypothesis_of_kernel_bound_large_constant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TypeAsm
open Formalism.BasicNotions
namespace GlobalTheory.TypeAsm
theorem _root_.solution : GapC :=
  ⟨1801, fun _ _ _ _ _ _ _ _ _ _ hCl h => gap_hypothesis_of_kernel_bound_large_constant hCl h⟩
end GlobalTheory.TypeAsm
