-- Prove2me | solution 1 for ThreeSumApsp.isPowPolylog_rpow_mul_log_add_one_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T12:07:00.978341+00:00
-- url     : https://prove2.me/submissions/bb3910f2-8160-4376-b375-6b241500fff3

import Definitions.hex_e2.hex_bb.Def_Submission_PaperStatements
import Definitions.hex_a3.hex_5f.Def_Submission_ThreeSumApsp_Util_Asymptotics_Dominated
import Definitions.hex_d6.hex_e7.Def_Submission_ThreeSumApsp_Util_Asymptotics_Powers
import Definitions.hex_1b.hex_76.Def_Submission_ThreeSumApsp_Util_Log
import Definitions.hex_72.hex_8b.Def_Submission_ThreeSumApsp_Util_Asymptotics_PowPolylog
import Theorems.hex_67.hex_78.Thm_ThreeSumApsp_IsBigOPow_add
import Theorems.hex_03.hex_02.Thm_ThreeSumApsp_IsBigOPow_mul
import Theorems.hex_41.hex_06.Thm_ThreeSumApsp_IsBigOPow_pow
import Theorems.hex_8a.hex_eb.Thm_ThreeSumApsp_isPowPolylog_rpow__8aeb32
import Theorems.hex_e5.hex_66.Thm_ThreeSumApsp_isPowPolylog_log
import Theorems.hex_22.hex_6b.Thm_ThreeSumApsp_isPowPolylog_const
import Theorems.hex_1f.hex_13.Thm_ThreeSumApsp_IsPowPolylog_add
import Theorems.hex_89.hex_e4.Thm_ThreeSumApsp_IsPowPolylog_mul
import Theorems.hex_45.hex_a4.Thm_ThreeSumApsp_IsPowPolylog_pow
import Theorems.hex_f5.hex_73.Thm_ThreeSumApsp_Dominated_add
import Theorems.hex_26.hex_a4.Thm_ThreeSumApsp_Dominated_mul
import Theorems.hex_60.hex_0e.Thm_ThreeSumApsp_Dominated_pow


set_option autoImplicit false
section
open Filter Asymptotics
open ThreeSumApsp
variable {f g : ℕ → ℝ} {a b : ℝ}
namespace ThreeSumApsp
theorem _root_.solution (a : ℝ) (e : ℕ) :
    IsPowPolylog (fun n : ℕ => (n : ℝ) ^ a * (Real.log n + 1) ^ e) a := by
  have h := (isPowPolylog_rpow a).mul ((isPowPolylog_log.add (isPowPolylog_const 1)).pow e)
  rwa [zero_mul, add_zero] at h
end ThreeSumApsp
