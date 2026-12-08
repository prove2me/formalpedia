-- Prove2me | solution 3 for ThreeSumApsp.WordRam.exec_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:39:56.251371+00:00
-- url     : https://prove2.me/submissions/7c1ae51b-b630-49b0-8d31-8c09b2966b54

import Definitions.hex_df.hex_b3.Def_Submission_EndStatement
import Definitions.hex_f8.hex_c5.Def_Submission_ThreeSumApsp_Util_Basic
import Mathlib.Data.Set.Function
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_ae.hex_87.Def_Submission_ThreeSumApsp_Machine_Steps
set_option autoImplicit false
section
open ThreeSumApsp ThreeSumApsp.WordRam
open EndStatement (Instr exec loadWords)
variable {W : ℕ} {P : List Instr}
theorem solution (c : Cfg W) : exec P 0 c.pc c.mem = none := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold exec; try unfold c.pc; try unfold c.mem; first | rfl | simp_all | ring | omega | grind | aesop)
