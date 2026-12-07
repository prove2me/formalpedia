-- Prove2me | solution 3 for ThreeSumApsp.WordRam.effects_nil
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:59:45.389702+00:00
-- url     : https://prove2.me/submissions/84a49b73-edc6-4db8-839d-aa09ac0aad4b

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
theorem solution (m : ℤ → BitVec W) : effects [] m = m := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | simp
