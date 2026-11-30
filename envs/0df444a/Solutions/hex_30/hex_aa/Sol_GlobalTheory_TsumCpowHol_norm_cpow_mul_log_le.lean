-- Prove2me | solution 1 for GlobalTheory.TsumCpowHol.norm_cpow_mul_log_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:35:10.654379+00:00
-- url     : https://prove2.me/submissions/36c22978-b179-467a-8384-17b921231b5f

import Mathlib
import Definitions.hex_8d.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DirichletSeriesIntegralHolomorphic
import Theorems.hex_c5.hex_ac.Thm_GlobalTheory_TsumCpowHol_abs_log_le_rpow_add
import Theorems.hex_8e.hex_f5.Thm_GlobalTheory_TsumCpowHol_rpow_le_rpow_add_rpow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Metric
open GlobalTheory GlobalTheory.TsumCpowHol
namespace GlobalTheory.TsumCpowHol
theorem _root_.solution (c : ℝ) (hc : 0 < c) (s : ℂ) (δ lo hi : ℝ) (hδ : 0 < δ)
    (hlo : lo ≤ s.re - δ) (hhi : s.re + δ ≤ hi) :
    ‖(c : ℂ) ^ s * Complex.log c‖ ≤ 2 / δ * (c ^ lo + c ^ hi) := by
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hc, ← Complex.ofReal_log hc.le,
    Complex.norm_real, Real.norm_eq_abs]
  have hl := abs_log_le_rpow_add c δ hc hδ
  have hp := Real.rpow_pos_of_pos hc s.re
  have e1 := rpow_le_rpow_add_rpow c lo hi (s.re + δ) hc (by linarith) hhi
  have e2 := rpow_le_rpow_add_rpow c lo hi (s.re + -δ) hc (by linarith) (by linarith)
  calc c ^ s.re * |Real.log c| ≤ c ^ s.re * ((c ^ δ + c ^ (-δ)) / δ) :=
        mul_le_mul_of_nonneg_left hl hp.le
    _ = (c ^ (s.re + δ) + c ^ (s.re + -δ)) / δ := by
        rw [Real.rpow_add hc, Real.rpow_add hc]; ring
    _ ≤ ((c ^ lo + c ^ hi) + (c ^ lo + c ^ hi)) / δ := by
        apply div_le_div_of_nonneg_right _ hδ.le
        linarith
    _ = 2 / δ * (c ^ lo + c ^ hi) := by ring
end GlobalTheory.TsumCpowHol
