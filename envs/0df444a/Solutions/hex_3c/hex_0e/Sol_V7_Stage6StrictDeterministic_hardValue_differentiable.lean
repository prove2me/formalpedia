-- Prove2me | solution 1 for V7.Stage6StrictDeterministic.hardValue_differentiable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:01:31.760769+00:00
-- url     : https://prove2.me/submissions/84c3355d-b285-4fb2-8744-8d8e4a556255

import Definitions.hex_e4.hex_70.Def_V7_Proofs_Stage6StrictDeterministic_HSelection
import Mathlib.Analysis.Convex.Deriv
import Definitions.hex_c5.hex_c1.Def_V7_Proofs_Stage6StrictDeterministic_ScalarHard
import Theorems.hex_66.hex_95.Thm_V7_Stage6StrictDeterministic_hardValue_hasDerivAt

set_option autoImplicit true
open V7 V7.Stage6StrictDeterministic
namespace V7.Stage6StrictDeterministic
theorem _root_.solution {eps H : ℝ} (hH : 0 < H) :
    Differentiable ℝ (hardValue eps H) :=
  fun z ↦ (hardValue_hasDerivAt hH z).differentiableAt
end V7.Stage6StrictDeterministic
