-- Prove2me | solution 1 for GlobalTheory.TypeAsm.gapC
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:18:27.38089+00:00
-- url     : https://prove2.me/submissions/a2623dd4-472b-4b55-ab31-86532a3e1086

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
theorem solution : GapC := by
  exact ⟨1801, fun _ _ _ _ _ _ _ _ _ _ hCl h => gap_hypothesis_of_kernel_bound_large_constant hCl h⟩
