-- Prove2me | solution 1 for GlobalTheory.T.top_power_hermitian_form_density
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T19:27:24.492714+00:00
-- url     : https://prove2.me/submissions/634b2af7-fba9-47e5-b120-c02164870ac2

import Mathlib
import Definitions.hex_c1.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopPowerHermitianFormDensity
import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_55.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopPowerHermitianFormDensityStatement
import Theorems.hex_d6.hex_51.Thm_GlobalTheory_CxForm_DensPow_dens_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CxForm
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ) (H : Matrix (Fin n) (Fin n) ℂ), GlobalTheory.CxForm.dens (((∑ a, ∑ b, H a b • GlobalTheory.CxForm.sym (a, b) : GlobalTheory.CxForm.Ev n) ^ n : GlobalTheory.CxForm.Ev n) : GlobalTheory.CxForm.Alt n) = (n.factorial : ℂ) * H.det / (Complex.I / 2) ^ n := by
  first | exact @GlobalTheory.CxForm.DensPow.dens_pow | exact GlobalTheory.CxForm.DensPow.dens_pow | (intros; apply GlobalTheory.CxForm.DensPow.dens_pow <;> assumption)
end _root_.GlobalTheory.T
