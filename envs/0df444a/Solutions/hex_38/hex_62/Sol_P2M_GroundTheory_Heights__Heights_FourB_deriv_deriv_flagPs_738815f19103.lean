-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FourB_deriv_deriv_flagPs_738815f19103
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:00:10.468906+00:00
-- url     : https://prove2.me/submissions/9640952e-7b35-4c08-8023-cc81b1ccec05

import Mathlib
import Definitions.hex_92.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_FlagPsLine
import Definitions.hex_3a.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_FlagPsDeriv
import Theorems.hex_01.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_FourB_coeff_trace_kerPoly_5c2f5c53203a
import Theorems.hex_56.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_FourB_re_trace_sigTop_tail_2171dde6e7ba
import Theorems.hex_60.hex_cb.Thm_P2M_GroundTheory_Heights__Heights_FourB_flagPs_smul_f31e9d73e759
import Theorems.hex_05.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_FourB_coeff_det_one_add_X_sq_smul_b3e8f8511644
import Theorems.hex_aa.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_FourB_deriv_deriv_log_norm_eval_1579c03559df
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FourB
open Polynomial Matrix
noncomputable section
variable {N : ℕ} (p i : ℕ) (hi : i ≤ N)
namespace GroundTheory.Heights₂.Heights.FourB
theorem _root_.solution (u : LowerPair N → ℂ) :
    deriv (deriv fun t : ℝ => flagPs N p i hi (t • u)) 0 = 2 * tailSum p i (lowerMatrix u) := by
  simp only [flagPs_smul]
  obtain ⟨h0, h1, h2⟩ := coeff_det_one_add_X_sq_smul (kerPoly p i hi (lowerMatrix u))
  rw [deriv_deriv_log_norm_eval _ h0 h1, h2, coeff_trace_kerPoly, re_trace_sigTop_tail]
end GroundTheory.Heights₂.Heights.FourB
