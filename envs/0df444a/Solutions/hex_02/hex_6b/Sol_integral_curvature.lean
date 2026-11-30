-- Prove2me | solution 1 for integral_curvature
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:30:41.027228+00:00
-- url     : https://prove2.me/submissions/7830bb6a-2db5-4d6d-8076-cac087050902

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_8d.hex_43.Thm_continuous_coefOf
public import Theorems.hex_ec.hex_6b.Thm_continuous_dMix
public import Theorems.hex_a4.hex_c9.Thm_hasDerivWithinAt_curv
public import Theorems.hex_cc.hex_bc.Thm_IsAdmissiblePath_hasDerivWithinAt
public import Theorems.hex_27.hex_56.Thm_circ_mem_ball
public import Theorems.hex_ca.hex_dd.Thm_continuousOn_holA_integrand
public import Theorems.hex_8d.hex_0f.Thm_continuousOn_holW
public import Theorems.hex_9e.hex_e4.Thm_holW_spec


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology Asymptotics
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (hG : DifferentiableOn ℂ G (ball 0 1)) {r : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) :
    (∫ t in (0 : ℝ)..(2 * π), star (holW G k r t) * coefOf k (dMix G r t) * holW G k r t) =
      star (holV G k r) * coefRad G k r * holV G k r - coefRad G k r -
        (I * k ^ 2 / 2) • holA G k r := by
  have hW0 := (holW_spec k isOpen_ball hG (circ_mem_ball hr)).1
  have hWc := continuousOn_holW k hG hr
  have hPc : ContinuousOn (fun t => star (holW G k r t) * coefOf k (dMix G r t) * holW G k r t)
      (Icc 0 (2 * π)) :=
    ((continuous_star.comp_continuousOn hWc).mul
      ((continuous_coefOf k).comp (continuous_dMix hG hr)).continuousOn).mul hWc
  have hQc : ContinuousOn (fun t => (I * k ^ 2 / 2) •
      (((jac G r t : ℝ) : ℂ) • (star (holW G k r t) * projE0 * holW G k r t))) (Icc 0 (2 * π)) := by
    have hh := (continuousOn_holA_integrand k hG hr).const_smul (I * k ^ 2 / 2)
    convert hh using 1 <;> ext t <;> simp
  have hint := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le two_pi_pos.le
      (fun t ht => (hasDerivWithinAt_curv k hG hr ht).continuousWithinAt) (fun t ht =>
        ((hasDerivWithinAt_curv k hG hr (Ioo_subset_Icc_self ht)).hasDerivAt
          (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt)
      ((hPc.add hQc).intervalIntegrable_of_Icc two_pi_pos.le)
  rw [intervalIntegral.integral_add (hPc.intervalIntegrable_of_Icc two_pi_pos.le)
    (hQc.intervalIntegrable_of_Icc two_pi_pos.le), intervalIntegral.integral_smul] at hint
  have he : exp (((2 * π : ℝ) : ℂ) * I) = 1 := by
    push_cast; exact Complex.exp_two_pi_mul_I
  simp only [dRad, ← show coefRad G k r = coefOf k (deriv G r) from rfl, he, one_mul, mul_one, ofReal_zero, zero_mul, Complex.exp_zero,
    hW0, star_one] at hint
  rw [← holA, ← holV] at hint
  rw [← hint]; abel
