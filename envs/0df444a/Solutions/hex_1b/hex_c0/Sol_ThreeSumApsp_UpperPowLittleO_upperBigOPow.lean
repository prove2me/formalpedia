-- Prove2me | solution 1 for ThreeSumApsp.UpperPowLittleO.upperBigOPow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T12:07:13.668716+00:00
-- url     : https://prove2.me/submissions/fb5f3c62-fd37-4271-9b60-49147a09883b

import Definitions.hex_fe.hex_5f.Def_Submission_ThreeSumApsp_Util_Asymptotics_PowLittleO
import Definitions.hex_d2.hex_fa.Def_Submission_ThreeSumApsp_Util_Asymptotics_UpperBounds
import Theorems.hex_fd.hex_00.Thm_ThreeSumApsp_IsBigOPow_upperBigOPow
import Theorems.hex_9f.hex_32.Thm_ThreeSumApsp_UpperBigOPow_mono_left
import Theorems.hex_ab.hex_3a.Thm_ThreeSumApsp_UpperPowPolylog_mono_left
import Theorems.hex_98.hex_5f.Thm_ThreeSumApsp_UpperPowPolylog_upperBigOPow
import Theorems.hex_3a.hex_66.Thm_ThreeSumApsp_UpperPowLittleO_mono_left
import Theorems.hex_bd.hex_81.Thm_ThreeSumApsp_UpperPowLittleO_exists_isPowLittleO
import Theorems.hex_e5.hex_2b.Thm_ThreeSumApsp_Dominated_mono_left
import Theorems.hex_28.hex_c5.Thm_ThreeSumApsp_IsBigOPow_mono_left
import Theorems.hex_30.hex_c2.Thm_ThreeSumApsp_IsPowLittleO_isBigOPow
import Theorems.hex_b6.hex_de.Thm_ThreeSumApsp_IsPowPolylog_isBigOPow
import Theorems.hex_c5.hex_a3.Thm_ThreeSumApsp_IsPowPolylog_mono_left


set_option autoImplicit false
section
open Filter Asymptotics
open ThreeSumApsp
variable {f f' g : ℕ → ℝ} {a b : ℝ}
open ThreeSumApsp.UpperPowLittleO
namespace ThreeSumApsp.UpperPowLittleO
theorem _root_.solution (h : UpperPowLittleO f a) (hab : a < b) : UpperBigOPow f b := by
  obtain ⟨g, -, hg, hfg⟩ := h.exists_isPowLittleO
  exact (hg.isBigOPow hab).upperBigOPow.mono_left hfg
end ThreeSumApsp.UpperPowLittleO
