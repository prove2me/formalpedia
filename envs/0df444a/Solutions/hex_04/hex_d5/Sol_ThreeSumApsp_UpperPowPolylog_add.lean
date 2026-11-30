-- Prove2me | solution 1 for ThreeSumApsp.UpperPowPolylog.add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T12:07:07.892331+00:00
-- url     : https://prove2.me/submissions/18006257-944a-42a1-81e6-692e32407c23

import Definitions.hex_fe.hex_5f.Def_Submission_ThreeSumApsp_Util_Asymptotics_PowLittleO
import Definitions.hex_d2.hex_fa.Def_Submission_ThreeSumApsp_Util_Asymptotics_UpperBounds
import Theorems.hex_9f.hex_32.Thm_ThreeSumApsp_UpperBigOPow_mono_left
import Theorems.hex_3c.hex_5a.Thm_ThreeSumApsp_IsPowPolylog_upperPowPolylog
import Theorems.hex_ab.hex_3a.Thm_ThreeSumApsp_UpperPowPolylog_mono_left
import Theorems.hex_f6.hex_70.Thm_ThreeSumApsp_UpperPowPolylog_exists_isPowPolylog
import Theorems.hex_28.hex_85.Thm_ThreeSumApsp_UpperPowPolylog_mono
import Theorems.hex_f5.hex_73.Thm_ThreeSumApsp_Dominated_add
import Theorems.hex_e5.hex_2b.Thm_ThreeSumApsp_Dominated_mono_left
import Theorems.hex_67.hex_78.Thm_ThreeSumApsp_IsBigOPow_add
import Theorems.hex_23.hex_db.Thm_ThreeSumApsp_IsBigOPow_mono
import Theorems.hex_28.hex_c5.Thm_ThreeSumApsp_IsBigOPow_mono_left
import Theorems.hex_32.hex_10.Thm_ThreeSumApsp_IsPowLittleO_add
import Theorems.hex_f0.hex_42.Thm_ThreeSumApsp_IsPowLittleO_mono
import Theorems.hex_1f.hex_13.Thm_ThreeSumApsp_IsPowPolylog_add
import Theorems.hex_33.hex_84.Thm_ThreeSumApsp_IsPowPolylog_mono
import Theorems.hex_c5.hex_a3.Thm_ThreeSumApsp_IsPowPolylog_mono_left


set_option autoImplicit false
section
open Filter Asymptotics
open ThreeSumApsp
variable {f f' g : ℕ → ℝ} {a b : ℝ}
open ThreeSumApsp.UpperPowPolylog
namespace ThreeSumApsp.UpperPowPolylog
theorem _root_.solution (hf : UpperPowPolylog f a) (hg : UpperPowPolylog g a) :
    UpperPowPolylog (fun n => f n + g n) a := by
  obtain ⟨F, -, hF, hfF⟩ := hf.exists_isPowPolylog
  obtain ⟨G, -, hG, hgG⟩ := hg.exists_isPowPolylog
  exact (hF.add hG).upperPowPolylog.mono_left
    ((hfF.and hgG).mono fun n hn => add_le_add hn.1 hn.2)
end ThreeSumApsp.UpperPowPolylog
