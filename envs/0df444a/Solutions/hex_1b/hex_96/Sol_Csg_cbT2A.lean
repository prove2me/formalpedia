-- Prove2me | solution 1 for Csg.cbT2A
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T01:03:00.599803+00:00
-- url     : https://prove2.me/submissions/f67898b7-79e9-40f7-adc7-65f30eeb8b7d

import Definitions.hex_12.hex_fc.Def_Csg_CoBuchiOp
import Definitions.hex_6f.hex_d8.Def_Csg_ReachCertificate
import Definitions.hex_38.hex_09.Def_Csg_SafetyCertificate
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Probability.Distributions.Uniform
import Definitions.hex_6e.hex_0b.Def_Csg_ConcurrentCoBuchiExample
import Theorems.hex_0f.hex_92.Thm_Csg_cbExpect_t2b
import Theorems.hex_c8.hex_a3.Thm_Csg_cbExpect_t2d

set_option autoImplicit true
open Csg
namespace Csg
theorem _root_.solution (i : RowMove) (j : ColMove) (v : CBState → ℝ) :
    (cbCSG.stageGame .t2 v).A i j = if i = .b then v .t2 else (v .t1 + v .t3) / 2 := by
  change cbCSG.r .t2 i j + cbCSG.expect .t2 i j v = if i = .b then v .t2 else (v .t1 + v .t3) / 2
  rw [cbCSG_r]
  rcases i with _ | _
  · rw [cbExpect_t2b]; simp
  · rw [cbExpect_t2d]; simp
end Csg
