-- Prove2me | solution 1 for ThreeSumApsp.IsPowPolylog.add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T11:20:52.930866+00:00
-- url     : https://prove2.me/submissions/203f6010-ec65-4192-a73a-6867bdb8000c

import Definitions.hex_e2.hex_bb.Def_Submission_PaperStatements
import Definitions.hex_a3.hex_5f.Def_Submission_ThreeSumApsp_Util_Asymptotics_Dominated
import Definitions.hex_d6.hex_e7.Def_Submission_ThreeSumApsp_Util_Asymptotics_Powers
import Definitions.hex_1b.hex_76.Def_Submission_ThreeSumApsp_Util_Log
import Definitions.hex_72.hex_8b.Def_Submission_ThreeSumApsp_Util_Asymptotics_PowPolylog
import Theorems.hex_67.hex_78.Thm_ThreeSumApsp_IsBigOPow_add
import Theorems.hex_f5.hex_73.Thm_ThreeSumApsp_Dominated_add
import Theorems.hex_91.hex_d5.Thm_ThreeSumApsp_Dominated_trans
import Theorems.hex_a3.hex_ce.Thm_ThreeSumApsp_isBigO_rpow_mul_log_pow_of_le


set_option autoImplicit false
section
open Filter Asymptotics
open ThreeSumApsp
variable {f g : ℕ → ℝ} {a b : ℝ}
open ThreeSumApsp.IsPowPolylog
namespace ThreeSumApsp.IsPowPolylog
theorem _root_.solution (hf : IsPowPolylog f a) (hg : IsPowPolylog g a) :
    IsPowPolylog (fun n => f n + g n) a := by
  obtain ⟨e₁, hf⟩ := hf
  obtain ⟨e₂, hg⟩ := hg
  exact ⟨max e₁ e₂, (hf.trans (isBigO_rpow_mul_log_pow_of_le le_rfl (le_max_left _ _))).add
    (hg.trans (isBigO_rpow_mul_log_pow_of_le le_rfl (le_max_right _ _)))⟩
end ThreeSumApsp.IsPowPolylog
