-- Prove2me | solution 1 for RSSD.RLM.vT_rep_line
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T13:15:17.483829+00:00
-- url     : https://prove2.me/submissions/5403b9bf-3aa3-422d-bef3-d5318a7ca2ec
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_02.hex_c1.Thm_RoughSurfaceScattering_divergence_halfdisc
import Theorems.hex_d4.hex_02.Thm_RoughSurfaceScattering_phi_decay
import Theorems.hex_26.hex_06.Thm_RoughSurfaceScattering_besselJ0_asymptotics
import Theorems.hex_b5.hex_5c.Thm_RoughSurfaceScattering_besselY0_asymptotics
import Theorems.hex_1f.hex_da.Thm_RoughSurfaceScattering_hankel01_outgoing
import Theorems.hex_d2.hex_d7.Thm_RoughSurfaceScattering_phi_sommerfeld
import Theorems.hex_db.hex_e4.Thm_RoughSurfaceScattering_Gimp_kernel_decay_c2
import Theorems.hex_f5.hex_d5.Thm_RoughSurfaceScattering_Gimp_helmholtz_x
import Theorems.hex_5b.hex_8d.Thm_RoughSurfaceScattering_helmholtz_descent_harmonic
import Theorems.hex_a1.hex_11.Thm_RoughSurfaceScattering_harmonic_gradient_estimate_C_R3
import Theorems.hex_98.hex_93.Thm_RoughSurfaceScattering_halfplane_dprc_of_sommerfeld
import Theorems.hex_69.hex_fc.Thm_RoughSurfaceScattering_phi_helmholtz
import Theorems.hex_31.hex_cf.Thm_RoughSurfaceScattering_uprc_rep_every_height
import Theorems.hex_7e.hex_07.Thm_RoughSurfaceScattering_Phi_vertical_difference_decay
import Theorems.hex_50.hex_c4.Thm_RoughSurfaceScattering_helmholtz_unique_continuation
import Theorems.hex_53.hex_e2.Thm_RoughSurfaceScattering_helmholtz_gradient_estimate
import Theorems.hex_ed.hex_14.Thm_RoughSurfaceScattering_dirichlet_slab_bound
import Definitions.hex_6d.hex_71.Def_RSSD_core
import Theorems.hex_f3.hex_a2.Thm_RSSD_RLM_vT_helm
import Theorems.hex_8b.hex_d9.Thm_RSSD_RLU_uprc_raise
import Theorems.hex_3e.hex_47.Thm_RSSD_RLM_rep_line

namespace RSSD


section

open MeasureTheory Filter Topology InnerProductSpace
open MeasureTheory Metric Filter Topology
open MeasureTheory Metric Filter Topology InnerProductSpace
open RoughSurfaceScattering



















lemma harmonic_le_self (n : ℕ) : (harmonic n : ℝ) ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [harmonic_succ]
    push_cast
    have : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
    linarith

lemma harmonic_nonneg' (n : ℕ) : (0 : ℝ) ≤ harmonic n := by
  unfold harmonic
  push_cast
  exact Finset.sum_nonneg fun i _ => by positivity




lemma fact_sq_ge (m : ℕ) : (m.factorial : ℝ) ≤ (m.factorial : ℝ) ^ 2 := by
  have h1 : (1 : ℝ) ≤ m.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr m.factorial_ne_zero
  nlinarith



lemma besselJ0_eq (x : ℝ) : besselJ0 x = PJ ((x / 2) ^ 2) := by
  unfold besselJ0 PJ cJ
  congr 1; funext m
  rw [← pow_mul]; ring

lemma besselY0_eq (x : ℝ) :
    besselY0 x = 2 / Real.pi * (Real.log (x / 2) + Real.eulerMascheroniConstant) *
      PJ ((x / 2) ^ 2) + 2 / Real.pi * ((x / 2) ^ 2 * PS ((x / 2) ^ 2)) := by
  unfold besselY0
  rw [besselJ0_eq]
  congr 2
  unfold PS cS
  rw [← tsum_mul_left]
  congr 1; funext m
  rw [← pow_mul, pow_succ]; ring







/-- `Φ_k(x,z) = a(x-z) Φ₀(x,z) + b(x-z)` away from the source point. -/
lemma phi_decomp (k : ℝ) (hk : 0 < k) (x z : R2) (hx : x ≠ z) :
    Phi k x z = aF k (x - z) * Phi 0 x z + bF k (x - z) := by
  have hr : 0 < ‖x - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hlog : Real.log (k * ‖x - z‖ / 2) = Real.log ‖x - z‖ + Real.log (k / 2) := by
    rw [show k * ‖x - z‖ / 2 = ‖x - z‖ * (k / 2) by ring,
      Real.log_mul hr.ne' (by positivity)]
  have hlog2 : Real.log (1 / ‖x - z‖) = -Real.log ‖x - z‖ := by rw [one_div, Real.log_inv]
  simp only [Phi, hk.ne', if_false, if_true, hankel01, aF, bF, tq]
  rw [besselJ0_eq, besselY0_eq, hlog, hlog2]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring


lemma abs_cJ_le (m : ℕ) : |cJ m| ≤ 1 / (m.factorial : ℝ) := by
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  rw [cJ, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]
  exact div_le_div_of_nonneg_left (by positivity) hf (fact_sq_ge m)








lemma aF_eq (k : ℝ) (w : R2) : aF k w = (PJ (k ^ 2 / 4 * ‖w‖ ^ 2) : ℂ) := by
  unfold aF tq; congr 2; ring

lemma phi0_eq (x z : R2) :
    Phi 0 x z = ((-(1 / (4 * Real.pi)) * Real.log (‖x - z‖ ^ 2) : ℝ) : ℂ) := by
  simp only [Phi, if_true]
  congr 1
  rw [Real.log_pow, one_div, one_div, Real.log_inv]; push_cast; field_simp; ring








lemma Entire.summable {c : ℕ → ℝ} (hc : Entire c) (s : ℝ) : Summable fun m => c m * s ^ m :=
  Summable.of_norm_bounded (hc |s| (abs_nonneg _)) fun m => by
    rw [Real.norm_eq_abs, abs_mul, abs_pow]

lemma Entire.dco {c : ℕ → ℝ} (hc : Entire c) : Entire (Dco c) := by
  intro r hr
  have h := (summable_nat_add_iff 1).mpr (hc (2 * (r + 1)) (by positivity))
  refine h.of_nonneg_of_le (fun m => by positivity) fun m => ?_
  simp only [RSSD.Dco]
  rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (m : ℝ) + 1)]
  have h1 : ((m : ℝ) + 1) ≤ 2 ^ (m + 1) := by
    have := Nat.lt_two_pow_self (n := m + 1)
    exact_mod_cast this.le
  have h2 : r ^ m ≤ (r + 1) ^ (m + 1) :=
    (pow_le_pow_left₀ hr (by linarith) m).trans (pow_le_pow_right₀ (by linarith) (by omega))
  calc ((m : ℝ) + 1) * |c (m + 1)| * r ^ m = |c (m + 1)| * (((m : ℝ) + 1) * r ^ m) := by ring
    _ ≤ |c (m + 1)| * (2 ^ (m + 1) * (r + 1) ^ (m + 1)) := by gcongr
    _ = |c (m + 1)| * (2 * (r + 1)) ^ (m + 1) := by rw [mul_pow]

lemma Entire.sh {c : ℕ → ℝ} (hc : Entire c) : Entire (Sh c) := by
  intro r hr
  rw [← summable_nat_add_iff 1]
  refine ((hc r hr).mul_left r).congr fun m => ?_
  simp only [RSSD.Sh, pow_succ]; ring

lemma mul_Pser {c : ℕ → ℝ} (hc : Entire c) (s : ℝ) : s * Pser c s = Pser (Sh c) s := by
  unfold Pser
  rw [(hc.sh.summable s).tsum_eq_zero_add, ← tsum_mul_left]
  simp only [Sh, zero_mul, zero_add]
  congr 1; funext m; ring

lemma hasDerivAt_Pser {c : ℕ → ℝ} (hc : Entire c) (s : ℝ) :
    HasDerivAt (Pser c) (Pser (Dco c) s) s := by
  set R := |s| + 1
  have hR : 0 < R := by positivity
  have hsum : Summable fun m => |c m| * ((m : ℝ) * R ^ (m - 1)) := by
    rw [← summable_nat_add_iff 1]
    refine (hc.dco R hR.le).congr fun m => ?_
    simp only [Dco, Nat.add_sub_cancel]
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (m : ℝ) + 1)]
    push_cast; ring
  have h := hasDerivAt_tsum_of_isPreconnected (g := fun m y => c m * y ^ m)
    (g' := fun m y => c m * ((m : ℝ) * y ^ (m - 1))) hsum isOpen_ball (convex_ball 0 R).isPreconnected
    (fun m y _ => (hasDerivAt_pow m y).const_mul (c m))
    (fun m y hy => by
      rw [mem_ball, dist_zero_right] at hy
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
      gcongr
      exact hy.le)
    (mem_ball_self hR) (hc.summable 0)
    (by rw [mem_ball, dist_zero_right, Real.norm_eq_abs]; linarith)
  have hs' : Summable fun m => c m * ((m : ℝ) * s ^ (m - 1)) := by
    rw [← summable_nat_add_iff 1]
    refine ((hc.dco).summable s).congr fun m => ?_
    simp only [Dco, Nat.add_sub_cancel]; push_cast; ring
  have e : (∑' m, c m * ((m : ℝ) * s ^ (m - 1))) = Pser (Dco c) s := by
    rw [hs'.tsum_eq_zero_add]
    simp only [Pser, Dco, Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel]
    congr 1; funext m; push_cast; ring
  rw [← e]; exact h

lemma entire_of_le (c : ℕ → ℝ) (h : ∀ m, |c m| ≤ 1 / (m.factorial : ℝ)) : Entire c := by
  intro r hr
  refine (Real.summable_pow_div_factorial r).of_nonneg_of_le (fun m => by positivity) fun m => ?_
  calc |c m| * r ^ m ≤ 1 / (m.factorial : ℝ) * r ^ m := by gcongr; exact h m
    _ = r ^ m / m.factorial := by ring

lemma entire_cJ : Entire cJ := entire_of_le cJ abs_cJ_le

lemma entire_cS : Entire cS := by
  refine entire_of_le cS fun m => ?_
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  have hH := harmonic_le_self (m + 1)
  have hH0 := harmonic_nonneg' (m + 1)
  have hfs : ((m + 1).factorial : ℝ) = (m + 1) * m.factorial := by
    push_cast [Nat.factorial_succ]; ring
  rw [cS, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hH0,
    abs_of_pos (by positivity), hfs]
  push_cast at hH
  have h1 : (1 : ℝ) ≤ m.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr m.factorial_ne_zero
  rw [div_le_div_iff₀ (by positivity) hf]
  have : (harmonic (m + 1) : ℝ) * m.factorial ≤ ((m : ℝ) + 1) * m.factorial :=
    mul_le_mul_of_nonneg_right hH (by positivity)
  have hX : (1 : ℝ) ≤ ((m : ℝ) + 1) * m.factorial := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hX (by linarith : (0:ℝ) ≤ ((m : ℝ) + 1) * m.factorial)]

/-- Bessel ODE for `P_J`: `(s P_J')' = -P_J`. -/
lemma coeff_J (m : ℕ) : Dco (Sh (Dco cJ)) m = -cJ m := by
  simp only [Dco, Sh, cJ]
  have hfs : ((m + 1).factorial : ℝ) = (m + 1) * m.factorial := by
    push_cast [Nat.factorial_succ]; ring
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  push_cast
  rw [hfs, pow_succ]
  field_simp

/-- the `Y₀` series part: `(s Q')' + Q = -P_J'` with `Q = Sh cS` -/
lemma coeff_S (m : ℕ) : Dco (Sh (Dco (Sh cS))) m = -(Sh cS m) - Dco cJ m := by
  cases m with
  | zero =>
    simp [Dco, Sh, cS, cJ, harmonic]
  | succ n =>
    simp only [Dco, Sh, cS, cJ]
    have hf1 : ((n + 1 + 1).factorial : ℝ) = (n + 2) * (n + 1).factorial := by
      push_cast [Nat.factorial_succ]; ring
    have hf : (0 : ℝ) < (n + 1).factorial := by exact_mod_cast (n + 1).factorial_pos
    have hH : (harmonic (n + 1 + 1) : ℝ) = harmonic (n + 1) + 1 / ((n : ℝ) + 2) := by
      rw [harmonic_succ]; push_cast; ring
    rw [hH, hf1]
    push_cast
    field_simp
    ring





lemma Pser_neg (c : ℕ → ℝ) (s : ℝ) : Pser (fun m => -c m) s = -Pser c s := by
  unfold Pser; rw [← tsum_neg]; congr 1; funext m; ring

lemma hasDerivAt_PJ (s : ℝ) : HasDerivAt PJ (PJ1 s) s := hasDerivAt_Pser entire_cJ s
lemma hasDerivAt_Qs (s : ℝ) : HasDerivAt Qs (Q1 s) s := hasDerivAt_Pser entire_cS.sh s

lemma thetaJ (s : ℝ) : HasDerivAt (fun s => s * PJ1 s) (-PJ s) s := by
  have e : (fun s => s * PJ1 s) = Pser (Sh (Dco cJ)) := funext fun s => mul_Pser entire_cJ.dco s
  rw [e]
  have h := hasDerivAt_Pser entire_cJ.dco.sh s
  have e2 : Pser (Dco (Sh (Dco cJ))) s = -PJ s := by
    rw [show Dco (Sh (Dco cJ)) = fun m => -cJ m from funext coeff_J, Pser_neg]; rfl
  rwa [e2] at h

lemma thetaQ (s : ℝ) : HasDerivAt (fun s => s * Q1 s) (-Qs s - PJ1 s) s := by
  have e : (fun s => s * Q1 s) = Pser (Sh (Dco (Sh cS))) :=
    funext fun s => mul_Pser entire_cS.sh.dco s
  rw [e]
  have h := hasDerivAt_Pser entire_cS.sh.dco.sh s
  have e2 : Pser (Dco (Sh (Dco (Sh cS)))) s = -Qs s - PJ1 s := by
    rw [show Dco (Sh (Dco (Sh cS))) = fun m => -(Sh cS m) - Dco cJ m from funext coeff_S]
    unfold Pser Qs PJ1 Pser
    rw [← tsum_neg, ← (entire_cS.sh.summable s).neg.tsum_sub (entire_cJ.dco.summable s)]
    congr 1; funext m; ring
  rwa [e2] at h

lemma Qs_eq (s : ℝ) : s * PS s = Qs s := mul_Pser entire_cS s



lemma hasDerivAt_ell (t : ℝ) (ht : t ≠ 0) : HasDerivAt ell (ell1 t) t :=
  (Real.hasDerivAt_log ht).const_mul _

lemma hasDerivAt_Jt (A t : ℝ) : HasDerivAt (Jt A) (J1t A t) t := by
  have := (hasDerivAt_PJ (A * t)).comp t ((hasDerivAt_id t).const_mul A)
  exact this.congr_deriv (by simp only [J1t]; ring)

lemma hasDerivAt_Rt (A t : ℝ) (ht : t ≠ 0) : HasDerivAt (Rt A) (R1t A t) t := by
  have hQ := (hasDerivAt_Qs (A * t)).comp t ((hasDerivAt_id t).const_mul A)
  have := ((hasDerivAt_Jt A t).mul (hasDerivAt_ell t ht)).add (hQ.const_mul (-(1 / (2 * Real.pi))))
  exact this.congr_deriv (by simp only [R1t]; ring)

lemma ode_Jt (A t : ℝ) : HasDerivAt (fun t => t * J1t A t) (-A * Jt A t) t := by
  have h := (thetaJ (A * t)).comp t ((hasDerivAt_id t).const_mul A)
  have e : (fun t => t * J1t A t) = (fun s => s * PJ1 s) ∘ fun t => A * id t := by
    funext t; simp [J1t]; ring
  rw [e]; exact h.congr_deriv (by simp only [Jt]; ring)

lemma ode_Rt (A t : ℝ) (ht : 0 < t) : HasDerivAt (fun t => t * R1t A t) (-A * Rt A t) t := by
  set F : ℝ → ℝ := fun t => ((A * t) * PJ1 (A * t)) * ell t + Jt A t * (-(1 / (4 * Real.pi))) +
    -(1 / (2 * Real.pi)) * ((A * t) * Q1 (A * t))
  have hev : F =ᶠ[𝓝 t] fun t => t * R1t A t := by
    filter_upwards [lt_mem_nhds ht] with u hu
    simp only [F, R1t, J1t, ell1]
    field_simp
  have hθJ := (thetaJ (A * t)).comp t ((hasDerivAt_id t).const_mul A)
  have hθQ := (thetaQ (A * t)).comp t ((hasDerivAt_id t).const_mul A)
  have hF : HasDerivAt F ((-PJ (A * t) * (A * 1)) * ell t + ((A * t) * PJ1 (A * t)) * ell1 t +
      J1t A t * (-(1 / (4 * Real.pi))) +
      -(1 / (2 * Real.pi)) * ((-Qs (A * t) - PJ1 (A * t)) * (A * 1))) t := by
    have := ((hθJ.mul (hasDerivAt_ell t ht.ne')).add
      ((hasDerivAt_Jt A t).mul_const (-(1 / (4 * Real.pi))))).add
      (hθQ.const_mul (-(1 / (2 * Real.pi))))
    simp only [Function.comp_def, id] at this
    exact this
  refine (hF.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  simp only [Rt, Jt, J1t, ell, ell1]
  field_simp
  ring

















lemma phi_eq_Qp (k : ℝ) (hk : 0 < k) (y z : R2) (hy : y ≠ z) :
    Phi k y z = Qp k (‖y - z‖ ^ 2) := by
  rw [phi_decomp k hk y z hy, aF_eq, phi0_eq]
  simp only [Qp, bF, Rt, Jt, ell]
  have htq : tq k (y - z) = k ^ 2 / 4 * ‖y - z‖ ^ 2 := by unfold tq; ring
  rw [htq, ← Qs_eq]
  push_cast
  ring

lemma hasDerivAt_Qp (k t : ℝ) (ht : t ≠ 0) : HasDerivAt (Qp k) (Qp1 k t) t := by
  have h := ((hasDerivAt_Rt (k ^ 2 / 4) t ht).ofReal_comp).add
    (((hasDerivAt_Jt (k ^ 2 / 4) t).ofReal_comp).const_mul (Complex.I / 4 -
    (((Real.log (k / 2) + Real.eulerMascheroniConstant) / (2 * Real.pi) : ℝ) : ℂ)))
  exact h





namespace DPLF

lemma dPhi_dy2_eq_up (k : ℝ) (hk : 0 < k) (x : R2) (h t : ℝ) (hx : h < x 1) :
    dPhi_dy2 k x (pt t h) = 2 * ((h - x 1 : ℝ) : ℂ) * Qp1 k ((x 0 - t) ^ 2 + (x 1 - h) ^ 2) := by
  unfold dPhi_dy2
  have hpt0 : (pt t h) 0 = t := by simp [pt]
  have hpt1 : (pt t h) 1 = h := by simp [pt]
  rw [hpt0, hpt1]
  set ρ : ℝ → ℝ := fun s => (x 0 - t) ^ 2 + (x 1 - s) ^ 2
  have hρ : ∀ s, ‖x - pt t s‖ ^ 2 = ρ s := fun s => by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    simp [pt, ρ, sq_abs]
  have hρpos : 0 < ρ h := by
    simp only [ρ]; nlinarith [sq_nonneg (x 0 - t), sq_pos_of_pos (sub_pos.mpr hx)]
  have hne : ∀ s, s < x 1 → x ≠ pt t s := fun s hs heq => by
    have := congrArg (fun y : R2 => y 1) heq
    simp [pt] at this; linarith
  have hev : (fun s => Phi k x (pt t s)) =ᶠ[𝓝 h] fun s => Qp k (ρ s) := by
    filter_upwards [gt_mem_nhds hx] with s hs
    rw [phi_eq_Qp k hk x (pt t s) (hne s hs), hρ]
  rw [hev.deriv_eq]
  have hρd : HasDerivAt ρ (2 * (h - x 1)) h := by
    have := ((hasDerivAt_const h (x 1)).sub (hasDerivAt_id h)).pow 2 |>.const_add ((x 0 - t) ^ 2)
    refine this.congr_deriv ?_
    simp; ring
  have hc := (hasDerivAt_Qp k (ρ h) hρpos.ne').scomp h hρd
  have e : (fun s => Qp k (ρ s)) = Qp k ∘ ρ := rfl
  rw [e, hc.deriv, Complex.real_smul]
  push_cast
  ring


end DPLF


open MeasureTheory Filter Topology InnerProductSpace
open RoughSurfaceScattering

namespace PDY


lemma ode_Q (k t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => (t : ℂ) * Qp1 k t) (-(c4 k) * Qp k t) t := by
  set β : ℂ := Complex.I / 4 -
    (((Real.log (k / 2) + Real.eulerMascheroniConstant) / (2 * Real.pi) : ℝ) : ℂ)
  have h := ((ode_Rt (k ^ 2 / 4) t ht).ofReal_comp).add
    (((ode_Jt (k ^ 2 / 4) t).ofReal_comp).const_mul β)
  have e : (fun t : ℝ => (t : ℂ) * Qp1 k t) =
      fun t => ((t * R1t (k ^ 2 / 4) t : ℝ) : ℂ) + β * ((t * J1t (k ^ 2 / 4) t : ℝ) : ℂ) := by
    funext t; simp only [Qp1, β]; push_cast; ring
  rw [e]
  refine h.congr_deriv ?_
  simp only [Qp, β, c4]; push_cast; ring

lemma hasDerivAt_ofReal_id (t : ℝ) : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
  simpa using (hasDerivAt_id t).ofReal_comp

lemma dQ1 (k t : ℝ) (ht : 0 < t) : HasDerivAt (Qp1 k) (Q2 k t) t := by
  have h := (ode_Q k t ht).div (hasDerivAt_ofReal_id t) (by exact_mod_cast ht.ne')
  have hev : (fun s : ℝ => (s : ℂ) * Qp1 k s / (s : ℂ)) =ᶠ[𝓝 t] Qp1 k := by
    filter_upwards [lt_mem_nhds ht] with s hs
    have : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    field_simp
  refine (h.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  have : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  simp only [Q2]; field_simp; ring

lemma step (k t : ℝ) (ht : 0 < t) (μ : ℂ) (u v : ℝ → ℂ) (u' v' : ℂ)
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s : ℝ => (-μ * u s - c4 k * v s) / (s : ℂ))
      (((-μ * u' - c4 k * v') - (-μ * u t - c4 k * v t) / (t : ℂ)) / (t : ℂ)) t := by
  have h := ((hu.const_mul (-μ)).sub (hv.const_mul (c4 k))).div (hasDerivAt_ofReal_id t)
    (by exact_mod_cast ht.ne')
  refine h.congr_deriv ?_
  have : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  simp only [Pi.sub_apply]
  field_simp

lemma dQ2 (k t : ℝ) (ht : 0 < t) : HasDerivAt (Q2 k) (Q3 k t) t := by
  have h := step k t ht 1 (Qp1 k) (Qp k) _ _ (dQ1 k t ht) (hasDerivAt_Qp k t ht.ne')
  have e : (fun s : ℝ => (-(1 : ℂ) * Qp1 k s - c4 k * Qp k s) / (s : ℂ)) = Q2 k := rfl
  rw [e] at h
  refine h.congr_deriv ?_
  have e2 : (-(1 : ℂ) * Qp1 k t - c4 k * Qp k t) / (t : ℂ) = Q2 k t := rfl
  rw [e2]; simp only [Q3]; ring

lemma dQ3 (k t : ℝ) (ht : 0 < t) : HasDerivAt (Q3 k) (Q4 k t) t := by
  have h := step k t ht 2 (Q2 k) (Qp1 k) _ _ (dQ2 k t ht) (dQ1 k t ht)
  have e : (fun s : ℝ => (-(2 : ℂ) * Q2 k s - c4 k * Qp1 k s) / (s : ℂ)) = Q3 k := rfl
  rw [e] at h
  refine h.congr_deriv ?_
  have e2 : (-(2 : ℂ) * Q2 k t - c4 k * Qp1 k t) / (t : ℂ) = Q3 k t := rfl
  rw [e2]; simp only [Q4]; ring



end PDY


open MeasureTheory Filter Topology InnerProductSpace
open RoughSurfaceScattering



open MeasureTheory Filter Topology InnerProductSpace
open RoughSurfaceScattering



open MeasureTheory Filter Topology InnerProductSpace
open RoughSurfaceScattering



open MeasureTheory Filter Topology InnerProductSpace
open RoughSurfaceScattering



open MeasureTheory Filter Topology InnerProductSpace
open RoughSurfaceScattering



open MeasureTheory Filter Topology InnerProductSpace
open RoughSurfaceScattering



open MeasureTheory Filter Topology InnerProductSpace
open RoughSurfaceScattering



open MeasureTheory Filter Topology InnerProductSpace
open RoughSurfaceScattering


end

section

open MeasureTheory Filter Topology
open RoughSurfaceScattering

namespace RLM

lemma hasFDerivAt_Qpn (k : ℝ) (x : R2) (hx : x ≠ 0) :
    HasFDerivAt (fun x' : R2 => Qp k (‖x'‖ ^ 2))
      ((innerSL ℝ x).smulRight (2 * Qp1 k (‖x‖ ^ 2))) x := by
  have hs : ‖x‖ ^ 2 ≠ 0 := by positivity
  have h1 := HasFDerivAt.comp x (hasDerivAt_Qp k _ hs).hasFDerivAt (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  refine h1.congr_fderiv ?_
  ext u
  simp [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  ring

lemma radial (k : ℝ) (hk : 0 < k) : ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r →
    ‖Qp k (r ^ 2)‖ ≤ C * r ^ (-(1/2:ℝ)) ∧
    ‖2 * (r : ℂ) * Qp1 k (r ^ 2) - Complex.I * k * Qp k (r ^ 2)‖ ≤ C * r ^ (-(3/2:ℝ)) := by
  obtain ⟨C1, hC1⟩ := phi_decay k hk
  obtain ⟨C2, hC2⟩ := phi_sommerfeld k hk
  refine ⟨|C1| + |C2|, by positivity, fun r hr => ?_⟩
  have r0 : 0 < r := by linarith
  set x : R2 := pt r 0 with hx
  have nx : ‖x‖ = r := by
    rw [hx, EuclideanSpace.norm_eq]; simp [pt, Fin.sum_univ_two, Real.sqrt_sq_eq_abs, abs_of_pos r0]
  have nx0 : ‖x - 0‖ = r := by rw [sub_zero, nx]
  have x0 : x ≠ 0 := by intro h; rw [h, norm_zero] at nx; linarith
  have hphi : ∀ y : R2, y ≠ 0 → Phi k y 0 = Qp k (‖y‖ ^ 2) := by
    intro y hy; rw [phi_eq_Qp k hk y 0 hy, sub_zero]
  have hev : (fun x' => Phi k x' 0) =ᶠ[𝓝 x] fun x' : R2 => Qp k (‖x'‖ ^ 2) := by
    filter_upwards [isOpen_ne.mem_nhds x0] with y hy using hphi y hy
  have hF : fderiv ℝ (fun x' => Phi k x' 0) x = (innerSL ℝ x).smulRight (2 * Qp1 k (‖x‖ ^ 2)) := by
    rw [hev.fderiv_eq]; exact (hasFDerivAt_Qpn k x x0).fderiv
  have hd := (hC1 0 x (by rw [nx0]; exact hr)).1
  have hs := hC2 0 x (by rw [nx0]; exact hr)
  rw [nx0, hphi x x0, nx] at hd
  rw [hF, hphi x x0, nx] at hs
  have hν : ‖x - 0‖⁻¹ • (x - 0) = pt 1 0 := by
    rw [nx0, sub_zero, hx]; ext i; fin_cases i <;> simp [pt, r0.ne']
  simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply] at hs
  have hin : inner ℝ x (‖x - 0‖⁻¹ • (x - 0)) = r := by
    rw [nx0, sub_zero, inner_smul_right, real_inner_self_eq_norm_sq, nx]; field_simp
  rw [hin, nx0] at hs
  have rp1 : 0 ≤ r ^ (-(1/2:ℝ)) := by positivity
  have rp3 : 0 ≤ r ^ (-(3/2:ℝ)) := by positivity
  constructor
  · calc _ ≤ C1 * r ^ (-(1/2:ℝ)) := hd
      _ ≤ (|C1| + |C2|) * r ^ (-(1/2:ℝ)) := by gcongr; linarith [le_abs_self C1, abs_nonneg C2]
  · calc _ = ‖(r • (2 * Qp1 k (r ^ 2)) : ℂ) - Complex.I * k * Qp k (r ^ 2)‖ := by
          rw [Complex.real_smul]; ring_nf
      _ ≤ C2 * r ^ (-(3/2:ℝ)) := hs
      _ ≤ (|C1| + |C2|) * r ^ (-(3/2:ℝ)) := by gcongr; linarith [le_abs_self C2, abs_nonneg C1]




lemma Dkap_apply (k : ℝ) (y x u : R2) : Dkap k y x u =
    -2 * (u 1 : ℂ) * Qp1 k (‖x - y‖ ^ 2) +
      4 * (((y 1 - x 1 : ℝ)) : ℂ) * (inner ℝ (x - y) u : ℝ) * PDY.Q2 k (‖x - y‖ ^ 2) := by
  simp [Dkap, ContinuousLinearMap.smulRight_apply]; rw [inner_sub_left]; push_cast; ring

lemma hasFDerivAt_kap (k : ℝ) (y x : R2) (hxy : x ≠ y) : HasFDerivAt (kap k y) (Dkap k y x) x := by
  have hs : 0 < ‖x - y‖ ^ 2 := by have := norm_pos_iff.2 (sub_ne_zero.2 hxy); positivity
  have hsub : HasFDerivAt (fun x' : R2 => x' - y) (ContinuousLinearMap.id ℝ R2) x :=
    (hasFDerivAt_id x).sub_const y
  have hn := (hasStrictFDerivAt_norm_sq (x - y)).hasFDerivAt.comp x hsub
  have hb := HasFDerivAt.comp x (PDY.dQ1 k _ hs).hasFDerivAt hn
  have hp : HasFDerivAt (fun x' : R2 => (x' 1 : ℝ)) (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).hasFDerivAt
  have ha : HasFDerivAt (fun x' : R2 => 2 * (((y 1 - x' 1 : ℝ)) : ℂ))
      ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (-2 : ℂ)) x := by
    have h1 := ((hasFDerivAt_const (y 1) x).sub hp)
    have h2 := (Complex.ofRealCLM.hasFDerivAt.comp x h1).const_mul (2 : ℂ)
    refine h2.congr_fderiv ?_
    ext u; simp [ContinuousLinearMap.smulRight_apply]; ring
  have := ha.mul hb
  refine this.congr_fderiv ?_
  ext u
  simp [Dkap, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  ring


lemma somm_id (k ρ : ℝ) (hρ : 0 < ρ) (a b u1 q0 q1 : ℂ) :
    (-2 * u1 * q1 + 4 * a * b * ((-(1 : ℂ) * q1 - ((k ^ 2 / 4 : ℝ) : ℂ) * q0) / ((ρ ^ 2 : ℝ) : ℂ))) -
      Complex.I * k * (b / ρ) * (2 * a * q1) =
    -2 * u1 * q1 + 2 * a * b * ((-2 * q1 - Complex.I * k / 2 * (2 * ρ * q1 - Complex.I * k * q0)) /
      ((ρ ^ 2 : ℝ) : ℂ)) := by
  have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  push_cast
  field_simp
  linear_combination (-(a * b * k ^ 2 * q0)) * Complex.I_sq


lemma coord1_le (z : R2) : |z 1| ≤ ‖z‖ := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  rw [Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (z 0)]

lemma rp_half (ρ : ℝ) (hρ : 0 < ρ) : ρ ^ (-(1/2:ℝ)) = ρ * ρ ^ (-(3/2:ℝ)) := by
  rw [← Real.rpow_one_add' hρ.le (by norm_num)]; norm_num

lemma kap_est (k : ℝ) (hk : 0 < k) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y x : R2, y 1 < x 1 → 1 ≤ ‖x - y‖ →
    ‖kap k y x‖ ≤ C * (x 1 - y 1) * ‖x - y‖ ^ (-(3/2:ℝ)) ∧
    (∀ u : R2, ‖Dkap k y x u - Complex.I * k * ((inner ℝ (x - y) u / ‖x - y‖ : ℝ) : ℂ) * kap k y x‖ ≤
        C * ‖x - y‖ ^ (-(3/2:ℝ)) * ‖u‖) ∧
    (∀ u : R2, ‖Dkap k y x u‖ ≤ C * (1 + (x 1 - y 1)) * ‖x - y‖ ^ (-(3/2:ℝ)) * ‖u‖) := by
  obtain ⟨C0, hC0, hr⟩ := radial k hk
  set C1 := C0 * (1 + k) with hC1
  have C1n : 0 ≤ C1 := by positivity
  refine ⟨6 * C1 + (k + k ^ 2) * C0, by positivity, fun y x hyx hρ1 => ?_⟩
  set ρ := ‖x - y‖ with hρdef
  have ρ0 : 0 < ρ := by linarith
  set d := x 1 - y 1 with hd
  have d0 : 0 < d := by linarith
  have dρ : d ≤ ρ := by
    have := coord1_le (x - y); simp only [PiLp.sub_apply] at this
    rw [abs_of_pos (by linarith)] at this; exact this
  set P := ρ ^ (-(3/2:ℝ)) with hP
  have P0 : 0 ≤ P := by positivity
  obtain ⟨h0, hδ⟩ := hr ρ hρ1
  rw [rp_half ρ ρ0, ← hP] at h0
  set q0 := Qp k (ρ ^ 2)
  set q1 := Qp1 k (ρ ^ 2)
  set δ := 2 * (ρ : ℂ) * q1 - Complex.I * k * q0 with hδdef
  have hq1 : ‖q1‖ ≤ C1 * P := by
    have e : 2 * (ρ : ℂ) * q1 = δ + Complex.I * k * q0 := by rw [hδdef]; ring
    have n1 : ‖2 * (ρ : ℂ) * q1‖ = 2 * ρ * ‖q1‖ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ρ0]; norm_num
    have n2 : ‖Complex.I * k * q0‖ = k * ‖q0‖ := by
      rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk, one_mul]
    have t : 2 * ρ * ‖q1‖ ≤ C0 * P + k * (C0 * (ρ * P)) := by
      rw [← n1, e]; refine (norm_add_le _ _).trans ?_; rw [n2]; gcongr
    have t2 : C0 * P + k * (C0 * (ρ * P)) ≤ 2 * ρ * (C1 * P) := by
      rw [hC1]; nlinarith [mul_nonneg hC0 P0, mul_nonneg (mul_nonneg hC0 P0) hk.le]
    exact le_of_mul_le_mul_left (show 2 * ρ * ‖q1‖ ≤ 2 * ρ * (C1 * P) by linarith) (by positivity)
  have ha : ‖(((y 1 - x 1 : ℝ)) : ℂ)‖ = d := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, abs_of_pos d0]
  have hkap : ‖kap k y x‖ ≤ 2 * C1 * d * P := by
    have hk' : kap k y x = 2 * (((y 1 - x 1 : ℝ)) : ℂ) * q1 := rfl
    rw [hk', norm_mul, norm_mul, ha, Complex.norm_two]
    nlinarith [mul_le_mul_of_nonneg_left hq1 (by positivity : (0:ℝ) ≤ 2 * d)]
  have nb : ∀ u : R2, ‖((inner ℝ (x - y) u : ℝ) : ℂ)‖ ≤ ρ * ‖u‖ := by
    intro u; rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _
  have nu1 : ∀ u : R2, ‖((u 1 : ℝ) : ℂ)‖ ≤ ‖u‖ := by
    intro u; rw [Complex.norm_real, Real.norm_eq_abs]; exact coord1_le u
  have ρ2 : ((ρ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : ρ ^ 2 ≠ 0)
  have nρ2 : ‖((ρ ^ 2 : ℝ) : ℂ)‖ = ρ ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have first : ∀ u : R2, ‖-2 * ((u 1 : ℝ) : ℂ) * q1‖ ≤ 2 * C1 * P * ‖u‖ := by
    intro u; rw [norm_mul, norm_mul, norm_neg, Complex.norm_two]
    nlinarith [nu1 u, norm_nonneg q1, norm_nonneg ((u 1 : ℝ) : ℂ), mul_le_mul (nu1 u) hq1 (norm_nonneg _) (norm_nonneg u)]
  refine ⟨?_, ?_, ?_⟩
  · calc _ ≤ 2 * C1 * d * P := hkap
      _ ≤ _ := by gcongr; nlinarith
  · intro u
    have e := somm_id k ρ ρ0 (((y 1 - x 1 : ℝ)) : ℂ) ((inner ℝ (x - y) u : ℝ) : ℂ) ((u 1 : ℝ) : ℂ) q0 q1
    have lhs : Dkap k y x u - Complex.I * k * ((inner ℝ (x - y) u / ‖x - y‖ : ℝ) : ℂ) * kap k y x =
      (-2 * ((u 1 : ℝ) : ℂ) * q1 + 4 * (((y 1 - x 1 : ℝ)) : ℂ) * ((inner ℝ (x - y) u : ℝ) : ℂ) *
        ((-(1 : ℂ) * q1 - ((k ^ 2 / 4 : ℝ) : ℂ) * q0) / ((ρ ^ 2 : ℝ) : ℂ))) -
      Complex.I * k * (((inner ℝ (x - y) u : ℝ) : ℂ) / ρ) * (2 * (((y 1 - x 1 : ℝ)) : ℂ) * q1) := by
      rw [Dkap_apply]; simp only [kap, PDY.Q2, PDY.c4]; push_cast; ring
    rw [lhs, e]
    have nX : ‖-2 * q1 - Complex.I * k / 2 * δ‖ ≤ 2 * C1 * P + k / 2 * (C0 * P) := by
      refine (norm_sub_le _ _).trans ?_
      have : ‖Complex.I * (k:ℂ) / 2 * δ‖ = k / 2 * ‖δ‖ := by
        rw [norm_mul, norm_div, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hk]; norm_num
      rw [this, norm_mul, norm_neg, Complex.norm_two]
      have := mul_le_mul_of_nonneg_left hδ (by positivity : (0:ℝ) ≤ k / 2)
      linarith
    refine (norm_add_le _ _).trans ?_
    have sec : ‖2 * (((y 1 - x 1 : ℝ)) : ℂ) * ((inner ℝ (x - y) u : ℝ) : ℂ) *
        ((-2 * q1 - Complex.I * k / 2 * (2 * ρ * q1 - Complex.I * k * q0)) / ((ρ ^ 2 : ℝ) : ℂ))‖ ≤
        2 * (2 * C1 * P + k / 2 * (C0 * P)) * ‖u‖ := by
      rw [← hδdef, norm_mul, norm_mul, norm_mul, norm_div, ha, nρ2, Complex.norm_two]
      have h1 : d * ‖((inner ℝ (x - y) u : ℝ) : ℂ)‖ ≤ ρ * (ρ * ‖u‖) :=
        mul_le_mul dρ (nb u) (norm_nonneg _) ρ0.le
      have h2 := mul_le_mul h1 nX (norm_nonneg _) (by positivity)
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [h2]
    have := first u
    have hu := norm_nonneg u
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg k) hC0) (mul_nonneg P0 hu)]
  · intro u
    rw [Dkap_apply]
    simp only [PDY.Q2, PDY.c4]
    refine (norm_add_le _ _).trans ?_
    have nq2 : ‖(-(1 : ℂ) * q1 - ((k ^ 2 / 4 : ℝ) : ℂ) * q0)‖ ≤ C1 * P + k ^ 2 / 4 * (C0 * (ρ * P)) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_neg, norm_one, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
      gcongr
    have sec : ‖4 * (((y 1 - x 1 : ℝ)) : ℂ) * ((inner ℝ (x - y) u : ℝ) : ℂ) *
        ((-(1 : ℂ) * q1 - ((k ^ 2 / 4 : ℝ) : ℂ) * q0) / ((‖x - y‖ ^ 2 : ℝ) : ℂ))‖ ≤
        d * (4 * C1 + k ^ 2 * C0) * P * ‖u‖ := by
      rw [← hρdef, norm_mul, norm_mul, norm_mul, norm_div, ha, nρ2,
        show ‖(4:ℂ)‖ = 4 by norm_num]
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      have h1 := mul_le_mul (nb u) nq2 (norm_nonneg _) (by positivity)
      have hu := norm_nonneg u
      have h2 : ρ * ‖u‖ * (C1 * P + k ^ 2 / 4 * (C0 * (ρ * P))) ≤ ρ ^ 2 * ‖u‖ * (C1 * P + k ^ 2 / 4 * C0 * P) := by
        have e1 : C1 * P ≤ ρ * (C1 * P) := by
          have := mul_le_mul_of_nonneg_right hρ1 (mul_nonneg C1n P0); linarith
        have e2 := mul_le_mul_of_nonneg_left e1 (mul_nonneg ρ0.le hu)
        have e3 : ρ * ‖u‖ * (C1 * P + k ^ 2 / 4 * (C0 * (ρ * P))) =
            ρ * ‖u‖ * (C1 * P) + ρ ^ 2 * ‖u‖ * (k ^ 2 / 4 * C0 * P) := by ring
        have e4 : ρ ^ 2 * ‖u‖ * (C1 * P + k ^ 2 / 4 * C0 * P) =
            ρ * ‖u‖ * (ρ * (C1 * P)) + ρ ^ 2 * ‖u‖ * (k ^ 2 / 4 * C0 * P) := by ring
        rw [e3, e4]; linarith
      have h4 := mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity : (0:ℝ) ≤ 4 * d)
      have e5 : 4 * d * ‖((inner ℝ (x - y) u : ℝ) : ℂ)‖ * ‖-(1:ℂ) * q1 - ((k ^ 2 / 4 : ℝ) : ℂ) * q0‖ =
          4 * d * (‖((inner ℝ (x - y) u : ℝ) : ℂ)‖ * ‖-(1:ℂ) * q1 - ((k ^ 2 / 4 : ℝ) : ℂ) * q0‖) := by ring
      have e6 : 4 * d * (ρ ^ 2 * ‖u‖ * (C1 * P + k ^ 2 / 4 * C0 * P)) =
          d * (4 * C1 + k ^ 2 * C0) * P * ‖u‖ * ρ ^ 2 := by ring
      rw [e5]; rw [e6] at h4; exact h4
    have := first u
    calc _ ≤ 2 * C1 * P * ‖u‖ + d * (4 * C1 + k ^ 2 * C0) * P * ‖u‖ := add_le_add (by
          simpa using this) sec
      _ ≤ _ := by
          have hu := norm_nonneg u
          have : 0 ≤ P * ‖u‖ := mul_nonneg P0 hu
          have a1 := mul_nonneg C1n this
          have a2 := mul_nonneg (mul_nonneg hC0 hk.le) this
          have a3 := mul_nonneg (mul_nonneg hC0 (sq_nonneg k)) this
          have a4 := mul_nonneg d0.le a1
          have a5 := mul_nonneg d0.le a2
          have e : (6 * C1 + (k + k ^ 2) * C0) * (1 + d) * P * ‖u‖ - (2 * C1 * P * ‖u‖ +
              d * (4 * C1 + k ^ 2 * C0) * P * ‖u‖) =
              4 * (C1 * (P * ‖u‖)) + C0 * k * (P * ‖u‖) + C0 * k ^ 2 * (P * ‖u‖) +
              2 * (d * (C1 * (P * ‖u‖))) + d * (C0 * k * (P * ‖u‖)) := by ring
          linarith

end RLM

end


section

open MeasureTheory
open RoughSurfaceScattering

attribute [local instance] instNACG_CLM2

namespace GIL

variable (K : R2 → ℝ → ℂ)


variable {K}


variable {U : Set R2}

lemma hasFDerivAt_K (h : Hyp K U) (t : ℝ) (x : R2) (hx : x ∈ U) :
    HasFDerivAt (fun x => K x t) (K1 K x t) x :=
  ((h.cd t x hx).differentiableAt (by norm_num)).hasFDerivAt

lemma hasFDerivAt_K1 (h : Hyp K U) (t : ℝ) (x : R2) (hx : x ∈ U) :
    HasFDerivAt (fun x => K1 K x t) (K2 K x t) x := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ (fun x => K x t)) x :=
    (h.cd t x hx).fderiv_right (m := 1) (by norm_num)
  exact (h1.differentiableAt (by norm_num)).hasFDerivAt

lemma continuousAt_K2 (h : Hyp K U) (t : ℝ) (x : R2) (hx : x ∈ U) :
    ContinuousAt (fun x => K2 K x t) x := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ (fun x => K x t)) x :=
    (h.cd t x hx).fderiv_right (m := 1) (by norm_num)
  have h2 : ContDiffAt ℝ 0 (fderiv ℝ (fderiv ℝ (fun x => K x t))) x :=
    h1.fderiv_right (m := 0) (by norm_num)
  exact h2.continuousAt

lemma integrable_K (h : Hyp K U) (x : R2) (hx : x ∈ U) : Integrable (K x) volume := by
  obtain ⟨r, hr, -, g, hg, hb⟩ := h.bd x hx
  exact hg.mono' (h.m0 x hx) (Filter.Eventually.of_forall fun t =>
    (hb x (Metric.mem_ball_self hr) t).1)

lemma integrable_K1 (h : Hyp K U) (x : R2) (hx : x ∈ U) : Integrable (K1 K x) volume := by
  obtain ⟨r, hr, -, g, hg, hb⟩ := h.bd x hx
  exact hg.mono' (h.m1 x hx) (Filter.Eventually.of_forall fun t =>
    (hb x (Metric.mem_ball_self hr) t).2.1)


lemma hasFDerivAt_int (h : Hyp K U) (x0 : R2) (hx0 : x0 ∈ U) :
    HasFDerivAt (fun x => ∫ t, K x t) (∫ t, K1 K x0 t) x0 := by
  obtain ⟨r, hr, hsub, g, hg, hb⟩ := h.bd x0 hx0
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := volume)
    (F := K) (F' := K1 K) (bound := g) (Metric.ball_mem_nhds x0 hr)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds x0 hr) fun x hx => h.m0 x (hsub hx))
    (integrable_K h x0 hx0) (h.m1 x0 hx0)
    (Filter.Eventually.of_forall fun t x hx => (hb x hx t).2.1) hg
    (Filter.Eventually.of_forall fun t x hx => hasFDerivAt_K h t x (hsub hx))

lemma hasFDerivAt_int1 (h : Hyp K U) (x0 : R2) (hx0 : x0 ∈ U) :
    HasFDerivAt (fun x => ∫ t, K1 K x t) (∫ t, K2 K x0 t) x0 := by
  obtain ⟨r, hr, hsub, g, hg, hb⟩ := h.bd x0 hx0
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := volume)
    (F := K1 K) (F' := K2 K) (bound := g) (Metric.ball_mem_nhds x0 hr)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds x0 hr) fun x hx => h.m1 x (hsub hx))
    (integrable_K1 h x0 hx0) (h.m2 x0 hx0)
    (Filter.Eventually.of_forall fun t x hx => (hb x hx t).2.2) hg
    (Filter.Eventually.of_forall fun t x hx => hasFDerivAt_K1 h t x (hsub hx))

lemma continuousAt_int2 (h : Hyp K U) (x0 : R2) (hx0 : x0 ∈ U) :
    ContinuousAt (fun x => ∫ t, K2 K x t) x0 := by
  obtain ⟨r, hr, hsub, g, hg, hb⟩ := h.bd x0 hx0
  exact continuousAt_of_dominated
    (Filter.eventually_of_mem (Metric.ball_mem_nhds x0 hr) fun x hx => h.m2 x (hsub hx))
    (Filter.eventually_of_mem (Metric.ball_mem_nhds x0 hr) fun x hx =>
      Filter.Eventually.of_forall fun t => (hb x hx t).2.2) hg
    (Filter.Eventually.of_forall fun t => continuousAt_K2 h t x0 hx0)


theorem contDiffOn_int (h : Hyp K U) : ContDiffOn ℝ 2 (fun x => ∫ t, K x t) U := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen h.isOpen]
  refine ⟨fun x hx => (hasFDerivAt_int h x hx).differentiableAt.differentiableWithinAt,
    fun h' => absurd h' (by simp), ?_⟩
  have e1 : ContDiffOn ℝ 1 (fun x => ∫ t, K1 K x t) U := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen h.isOpen]
    refine ⟨fun x hx => (hasFDerivAt_int1 h x hx).differentiableAt.differentiableWithinAt,
      fun h' => absurd h' (by simp), ?_⟩
    rw [contDiffOn_zero]
    refine ContinuousOn.congr (fun x hx => (continuousAt_int2 h x hx).continuousWithinAt) ?_
    intro x hx
    exact (hasFDerivAt_int1 h x hx).fderiv
  exact e1.congr fun x hx => (hasFDerivAt_int h x hx).fderiv


end GIL

end

section

open MeasureTheory
open RoughSurfaceScattering
open scoped ContDiff

attribute [local instance] instNACG_CLM2'

namespace LPG

attribute [local instance] instBS2

lemma norm_smul_clm1 (c : ℂ) (A : R2 →L[ℝ] ℂ) : ‖c • A‖ ≤ ‖c‖ * ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [ContinuousLinearMap.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (A.le_opNorm v) (norm_nonneg _)

lemma norm_smul_clm2 (c : ℂ) (A : R2 →L[ℝ] R2 →L[ℝ] ℂ) : ‖c • A‖ ≤ ‖c‖ * ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [ContinuousLinearMap.smul_apply]
  refine (norm_smul_clm1 c (A v)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (A.le_opNorm v) (norm_nonneg _)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]


lemma contDiffAt_P1 (Φ : R2 × P → ℂ) (q : R2 × P) (h : ContDiffAt ℝ 2 Φ q) :
    ContDiffAt ℝ 1 (P1 Φ) q := by
  have := ContDiffAt.fderiv (𝕜 := ℝ) (f := fun (q : R2 × P) (x' : R2) => Φ (x', q.2))
    (g := Prod.fst) (x₀ := q) (n := 2) (m := 1) ?_ contDiffAt_fst (by norm_num)
  · exact this
  · have e : Function.uncurry (fun (q : R2 × P) (x' : R2) => Φ (x', q.2)) =
        Φ ∘ fun p : (R2 × P) × R2 => (p.2, p.1.2) := rfl
    rw [e]
    exact h.comp _ (by fun_prop)

lemma contDiffAt_P2 (Φ : R2 × P → ℂ) (q : R2 × P) (h : ContDiffAt ℝ 2 Φ q) :
    ContinuousAt (P2 Φ) q := by
  have h1 : ∀ᶠ q' in nhds q, ContDiffAt ℝ 2 Φ q' := h.eventually (by simp)
  have := ContDiffAt.fderiv (𝕜 := ℝ) (f := fun (q : R2 × P) (x' : R2) => P1 Φ (x', q.2))
    (g := Prod.fst) (x₀ := q) (n := 1) (m := 0) ?_ contDiffAt_fst (by norm_num)
  · exact this.continuousAt
  · have e : Function.uncurry (fun (q : R2 × P) (x' : R2) => P1 Φ (x', q.2)) =
        P1 Φ ∘ fun p : (R2 × P) × R2 => (p.2, p.1.2) := rfl
    rw [e]
    exact (contDiffAt_P1 Φ q h).comp _ (by fun_prop)










end LPG

end

section

open MeasureTheory Filter Topology
open RoughSurfaceScattering

attribute [local instance] instNACG_CLM2R

attribute [local instance] instBS2R

namespace RLM

lemma bound_on {E : Type*} [NormedAddCommGroup E] (F : R2 × R2 → E) (S : Set (R2 × ℝ))
    (hS : IsCompact S) (h : ℝ) (hF : ∀ q ∈ S, ContinuousAt F (q.1, pt q.2 h)) :
    ∃ B, ∀ q ∈ S, ‖F (q.1, pt q.2 h)‖ ≤ B := by
  refine hS.exists_bound_of_continuousOn ?_
  intro q hq
  have lc : Continuous fun q : R2 × ℝ => (q.1, (pt q.2 h : R2)) := by
    have : (fun t : ℝ => (pt t h : R2)) = fun t => t • pt 1 0 + h • pt 0 1 := by
      funext t; ext i; fin_cases i <;> simp [pt]
    refine continuous_fst.prodMk ?_
    rw [show (fun q : R2 × ℝ => (pt q.2 h : R2)) = (fun t : ℝ => (pt t h : R2)) ∘ Prod.snd from rfl, this]
    fun_prop
  exact ((hF q hq).comp (f := fun q : R2 × ℝ => (q.1, pt q.2 h)) lc.continuousAt).continuousWithinAt

lemma Qp1_cd (k : ℝ) : ContDiffOn ℝ 2 (Qp1 k) (Set.Ioi 0) := by
  have o := isOpen_Ioi (a := (0:ℝ))
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen o]
  refine ⟨fun t ht => (PDY.dQ1 k t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  have e1 : Set.EqOn (deriv (Qp1 k)) (PDY.Q2 k) (Set.Ioi 0) := fun t ht => (PDY.dQ1 k t ht).deriv
  refine ContDiffOn.congr ?_ e1
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen o]
  refine ⟨fun t ht => (PDY.dQ2 k t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  have e2 : Set.EqOn (deriv (PDY.Q2 k)) (PDY.Q3 k) (Set.Ioi 0) := fun t ht => (PDY.dQ2 k t ht).deriv
  refine ContDiffOn.congr ?_ e2
  rw [contDiffOn_zero]
  exact fun t ht => (PDY.dQ3 k t ht).continuousAt.continuousWithinAt


lemma kapJ_cd (k : ℝ) (p : R2 × R2) (hp : p.1 ≠ p.2) : ContDiffAt ℝ 2 (kapJ k) p := by
  have hs : 0 < ‖p.1 - p.2‖ ^ 2 := by have := norm_pos_iff.2 (sub_ne_zero.2 hp); positivity
  have hQ : ContDiffAt ℝ 2 (Qp1 k) (‖p.1 - p.2‖ ^ 2) :=
    (Qp1_cd k).contDiffAt (Ioi_mem_nhds hs)
  have hn : ContDiff ℝ 2 (fun q : R2 × R2 => ‖q.1 - q.2‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_fst.sub contDiff_snd)
  have h2 : ContDiffAt ℝ 2 (fun q : R2 × R2 => Qp1 k (‖q.1 - q.2‖ ^ 2)) p :=
    hQ.comp (g := Qp1 k) (f := fun q : R2 × R2 => ‖q.1 - q.2‖ ^ 2) p hn.contDiffAt
  have hl : ContDiff ℝ 2 (fun q : R2 × R2 => (2 : ℂ) * (((q.2 1 - q.1 1 : ℝ)) : ℂ)) := by
    have : ContDiff ℝ 2 (fun q : R2 × R2 => (q.2 1 - q.1 1 : ℝ)) := by
      have c1 : ContDiff ℝ 2 (fun q : R2 × R2 => q.2 1) :=
        (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp contDiff_snd
      have c2 : ContDiff ℝ 2 (fun q : R2 × R2 => q.1 1) :=
        (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp contDiff_fst
      exact c1.sub c2
    exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp this)
  exact hl.contDiffAt.mul h2








lemma line_cont' (h : ℝ) : Continuous fun t : ℝ => (pt t h : R2) := by
  have : (fun t : ℝ => (pt t h : R2)) = fun t => t • pt 1 0 + h • pt 0 1 := by
    funext t; ext i; fin_cases i <;> simp [pt]
  rw [this]; fun_prop



lemma cT_zero (A : ℝ) (φ : ℝ → ℂ) (t : ℝ) (ht : t ∉ Set.Icc (-A) A) : cT A φ t = 0 := by
  simp [cT, Set.indicator_of_notMem ht]

lemma cT_le (A : ℝ) (φ : ℝ → ℂ) (M : ℝ) (hM : ∀ t, ‖φ t‖ ≤ M) (t : ℝ) :
    ‖cT A φ t‖ ≤ 2 * M * (Set.Icc (-A) A).indicator (fun _ => (1:ℝ)) t := by
  by_cases ht : t ∈ Set.Icc (-A) A
  · simp [cT, Set.indicator_of_mem ht, hM t]
  · simp [cT, Set.indicator_of_notMem ht]

lemma hypT (k : ℝ) (h A : ℝ) (φ : ℝ → ℂ) (hφ : AEStronglyMeasurable φ volume) (M : ℝ)
    (hM : ∀ t, ‖φ t‖ ≤ M) :
    GIL.Hyp (fun x t => kapJ k (x, pt t h) * cT A φ t) {x : R2 | h < x 1} := by
  set U : Set R2 := {x : R2 | h < x 1} with hUdef
  have hU : IsOpen U := isOpen_lt continuous_const ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).continuous)
  have hne : ∀ x ∈ U, ∀ t : ℝ, x ≠ pt t h := by
    intro x hx t e; rw [e] at hx; simp [hUdef, pt] at hx
  have hΦ : ∀ x ∈ U, ∀ t : ℝ, ContDiffAt ℝ 2 (kapJ k) (x, pt t h) := fun x hx t => kapJ_cd k _ (hne x hx t)
  have hc : AEStronglyMeasurable (cT A φ) volume :=
    (hφ.indicator measurableSet_Icc).const_mul 2
  set K : R2 → ℝ → ℂ := fun x t => kapJ k (x, pt t h) * cT A φ t with hK
  have hsl : ∀ x ∈ U, ∀ t : ℝ, ContDiffAt ℝ 2 (fun x => kapJ k (x, pt t h)) x := fun x hx t =>
    (hΦ x hx t).comp x (f := fun x => (x, pt t h)) (by fun_prop)
  have hK1 : ∀ x ∈ U, ∀ t, GIL.K1 K x t = cT A φ t • LPG.P1 (kapJ k) (x, pt t h) := by
    intro x hx t
    exact fderiv_mul_const ((hsl x hx t).differentiableAt (by norm_num)) (cT A φ t)
  have hP1d : ∀ x ∈ U, ∀ t : ℝ, DifferentiableAt ℝ (fun x' => LPG.P1 (kapJ k) (x', pt t h)) x := by
    intro x hx t
    exact (((LPG.contDiffAt_P1 (kapJ k) _ (hΦ x hx t)).comp x (f := fun x' => (x', pt t h))
      (by fun_prop)).differentiableAt (by norm_num))
  have hK2 : ∀ x ∈ U, ∀ t, GIL.K2 K x t = cT A φ t • LPG.P2 (kapJ k) (x, pt t h) := by
    intro x hx t
    have hev : (fun x' => GIL.K1 K x' t) =ᶠ[nhds x] fun x' => cT A φ t • LPG.P1 (kapJ k) (x', pt t h) := by
      filter_upwards [hU.mem_nhds hx] with x' hx'
      exact hK1 x' hx' t
    unfold GIL.K2
    rw [hev.fderiv_eq]
    exact ((hP1d x hx t).hasFDerivAt.const_smul (cT A φ t)).fderiv
  have lc := line_cont' h
  have c0 : ∀ x ∈ U, Continuous fun t : ℝ => kapJ k (x, pt t h) := fun x hx =>
    continuous_iff_continuousAt.2 fun t => ((hΦ x hx t).continuousAt).comp
      (f := fun s : ℝ => (x, pt s h)) (by fun_prop)
  have c1 : ∀ x ∈ U, Continuous fun t : ℝ => LPG.P1 (kapJ k) (x, pt t h) := fun x hx =>
    continuous_iff_continuousAt.2 fun t => ((LPG.contDiffAt_P1 (kapJ k) _ (hΦ x hx t)).continuousAt).comp
      (f := fun s : ℝ => (x, pt s h)) (by fun_prop)
  have c2 : ∀ x ∈ U, Continuous fun t : ℝ => LPG.P2 (kapJ k) (x, pt t h) := fun x hx =>
    continuous_iff_continuousAt.2 fun t => (LPG.contDiffAt_P2 (kapJ k) _ (hΦ x hx t)).comp
      (f := fun s : ℝ => (x, pt s h)) (by fun_prop)
  refine ⟨hU, fun t x hx => (hsl x hx t).mul contDiffAt_const, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact (c0 x hx).aestronglyMeasurable.mul hc
  · intro x hx
    have : (GIL.K1 K x) = fun t => cT A φ t • LPG.P1 (kapJ k) (x, pt t h) := funext (hK1 x hx)
    rw [this]
    exact hc.smul (c1 x hx).aestronglyMeasurable
  · intro x hx
    have : (GIL.K2 K x) = fun t => cT A φ t • LPG.P2 (kapJ k) (x, pt t h) := funext (hK2 x hx)
    rw [this]
    exact hc.smul (c2 x hx).aestronglyMeasurable
  · intro x0 hx0
    have hr : 0 < (x0 1 - h) / 2 := by simp [hUdef] at hx0; linarith
    set r := (x0 1 - h) / 2 with hrdef
    have hcb : Metric.closedBall x0 r ⊆ U := by
      intro x hx
      rw [Metric.mem_closedBall, dist_eq_norm] at hx
      have := coord1_le (x - x0); simp only [PiLp.sub_apply] at this
      have hx0' : h < x0 1 := hx0
      show h < x 1
      have := abs_le.1 (this.trans hx); linarith
    set S := Metric.closedBall x0 r ×ˢ Set.Icc (-A) A
    have hS : IsCompact S := (isCompact_closedBall x0 r).prod isCompact_Icc
    obtain ⟨B0, hB0⟩ := bound_on (kapJ k) S hS h fun q hq => (hΦ q.1 (hcb hq.1) q.2).continuousAt
    obtain ⟨B1, hB1⟩ := bound_on (LPG.P1 (kapJ k)) S hS h fun q hq =>
      (LPG.contDiffAt_P1 (kapJ k) _ (hΦ q.1 (hcb hq.1) q.2)).continuousAt
    obtain ⟨B2, hB2⟩ := bound_on (LPG.P2 (kapJ k)) S hS h fun q hq =>
      LPG.contDiffAt_P2 (kapJ k) _ (hΦ q.1 (hcb hq.1) q.2)
    set B := |B0| + |B1| + |B2|
    have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    set g : ℝ → ℝ := fun t => B * (2 * M * (Set.Icc (-A) A).indicator (fun _ => (1:ℝ)) t)
    have hg : Integrable g volume := by
      have : Integrable ((Set.Icc (-A) A).indicator (fun _ => (1:ℝ))) volume :=
        (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
      exact (this.const_mul (2 * M)).const_mul B
    have key : ∀ (x : R2), x ∈ Metric.ball x0 r → ∀ t (X : ℝ), 0 ≤ X →
        (t ∈ Set.Icc (-A) A → X ≤ B) → ‖cT A φ t‖ * X ≤ g t := by
      intro x hx t X hX0 hXB
      by_cases ht : t ∈ Set.Icc (-A) A
      · have := cT_le A φ M hM t
        have e : (Set.Icc (-A) A).indicator (fun _ => (1:ℝ)) t = 1 := by simp [Set.indicator_of_mem ht]
        rw [e, mul_one] at this
        show _ ≤ B * (2 * M * (Set.Icc (-A) A).indicator (fun _ => (1:ℝ)) t)
        rw [e, mul_one]
        nlinarith [hXB ht, norm_nonneg (cT A φ t)]
      · rw [cT_zero A φ t ht, norm_zero, zero_mul]
        show 0 ≤ B * (2 * M * (Set.Icc (-A) A).indicator (fun _ => (1:ℝ)) t)
        have : 0 ≤ (Set.Icc (-A) A).indicator (fun _ => (1:ℝ)) t :=
          Set.indicator_nonneg (fun _ _ => zero_le_one) t
        positivity
    have hBs : ∀ x ∈ Metric.ball x0 r, ∀ t ∈ Set.Icc (-A) A, (x, t) ∈ S := fun x hx t ht =>
      ⟨Metric.ball_subset_closedBall hx, ht⟩
    refine ⟨r, hr, (Metric.ball_subset_closedBall).trans hcb, g, hg, fun x hx t => ⟨?_, ?_, ?_⟩⟩
    · show ‖kapJ k (x, pt t h) * cT A φ t‖ ≤ g t
      rw [norm_mul, mul_comm]
      exact key x hx t _ (norm_nonneg _) fun ht => (hB0 _ (hBs x hx t ht)).trans
        (by have := le_abs_self B0; have := abs_nonneg B1; have := abs_nonneg B2; linarith)
    · rw [hK1 x ((Metric.ball_subset_closedBall.trans hcb) hx) t]
      refine (LPG.norm_smul_clm1 _ _).trans ?_
      exact key x hx t _ (norm_nonneg _) fun ht => (hB1 _ (hBs x hx t ht)).trans
        (by have := le_abs_self B1; have := abs_nonneg B0; have := abs_nonneg B2; linarith)
    · rw [hK2 x ((Metric.ball_subset_closedBall.trans hcb) hx) t]
      refine (LPG.norm_smul_clm2 _ _).trans ?_
      exact key x hx t _ (norm_nonneg _) fun ht => (hB2 _ (hBs x hx t ht)).trans
        (by have := le_abs_self B2; have := abs_nonneg B0; have := abs_nonneg B1; linarith)


lemma vT_cd (k h A : ℝ) (φ : ℝ → ℂ) (hφ : AEStronglyMeasurable φ volume) (M : ℝ)
    (hM : ∀ t, ‖φ t‖ ≤ M) : ContDiffOn ℝ 2 (vT k h A φ) {x : R2 | h < x 1} :=
  GIL.contDiffOn_int (hypT k h A φ hφ M hM)


lemma P1_kapJ (k : ℝ) (x y : R2) (hxy : x ≠ y) : LPG.P1 (kapJ k) (x, y) = Dkap k y x :=
  (hasFDerivAt_kap k y x hxy).fderiv

lemma vT_fderiv (k h A : ℝ) (φ : ℝ → ℂ) (hφ : AEStronglyMeasurable φ volume) (M : ℝ)
    (hM : ∀ t, ‖φ t‖ ≤ M) (x : R2) (hx : h < x 1) (u : R2) :
    fderiv ℝ (vT k h A φ) x u = ∫ t, cT A φ t * Dkap k (pt t h) x u := by
  have hH := hypT k h A φ hφ M hM
  have hne : ∀ t : ℝ, x ≠ pt t h := by
    intro t e; rw [e] at hx; simp [pt] at hx
  have hf := (GIL.hasFDerivAt_int hH x hx).fderiv
  have hv : vT k h A φ = fun x => ∫ t, kapJ k (x, pt t h) * cT A φ t := rfl
  rw [hv, hf, ContinuousLinearMap.integral_apply (GIL.integrable_K1 hH x hx)]
  congr 1; funext t
  have : GIL.K1 (fun x t => kapJ k (x, pt t h) * cT A φ t) x t =
      cT A φ t • LPG.P1 (kapJ k) (x, pt t h) :=
    fderiv_mul_const (((kapJ_cd k _ (hne t)).comp x (f := fun x => (x, pt t h))
      (by fun_prop)).differentiableAt (by norm_num)) (cT A φ t)
  rw [this, P1_kapJ k x _ (hne t)]; rfl

end RLM

end

section

open MeasureTheory Filter Topology
open RoughSurfaceScattering ComplexConjugate

attribute [local instance] instNACG_CLM2R5

namespace RLM

lemma ind_int (A : ℝ) : Integrable ((Set.Icc (-A) A).indicator (fun _ => (1:ℝ))) volume :=
  (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc

lemma ind_integral (A : ℝ) (hA : 0 ≤ A) :
    ∫ t, (Set.Icc (-A) A).indicator (fun _ => (1:ℝ)) t = 2 * A := by
  rw [integral_indicator measurableSet_Icc]
  simp; rw [max_eq_left (by linarith)]; ring

lemma int_bound (A : ℝ) (hA : 0 ≤ A) (F : ℝ → ℂ) (B : ℝ)
    (hF : ∀ t, ‖F t‖ ≤ B * (Set.Icc (-A) A).indicator (fun _ => (1:ℝ)) t) :
    ‖∫ t, F t‖ ≤ B * (2 * A) := by
  refine (norm_integral_le_of_norm_le ((ind_int A).const_mul B) (Eventually.of_forall hF)).trans ?_
  rw [integral_const_mul, ind_integral A hA]

lemma ind_eq (A t : ℝ) (ht : t ∈ Set.Icc (-A) A) : (Set.Icc (-A) A).indicator (fun _ => (1:ℝ)) t = 1 := by
  simp [Set.indicator_of_mem ht]

/-- pointwise integrand bound from a bound valid on `[-A, A]` -/
lemma pw (A : ℝ) (φ : ℝ → ℂ) (M : ℝ) (hM : ∀ t, ‖φ t‖ ≤ M) (t : ℝ) (X B : ℝ) (hX : 0 ≤ X)
    (hXB : t ∈ Set.Icc (-A) A → X ≤ B) :
    ‖cT A φ t‖ * X ≤ (2 * M * B) * (Set.Icc (-A) A).indicator (fun _ => (1:ℝ)) t := by
  by_cases ht : t ∈ Set.Icc (-A) A
  · rw [ind_eq A t ht, mul_one]
    have := cT_le A φ M hM t; rw [ind_eq A t ht, mul_one] at this
    have hB := hXB ht
    nlinarith [norm_nonneg (cT A φ t)]
  · rw [cT_zero A φ t ht, norm_zero, zero_mul]
    simp [Set.indicator_of_notMem ht]

lemma norm_pt_le (a b : ℝ) : ‖(pt a b : R2)‖ ≤ |a| + |b| := by
  have : (pt a b : R2) = a • pt 1 0 + b • pt 0 1 := by ext i; fin_cases i <;> simp [pt]
  rw [this]; refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  have h1 : ‖(pt 1 0 : R2)‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [pt, Fin.sum_univ_two]
  have h2 : ‖(pt 0 1 : R2)‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [pt, Fin.sum_univ_two]
  rw [h1, h2]; simp

/-- difference of unit vectors -/
lemma unit_diff (a b : R2) (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ ≤ 2 * ‖a - b‖ / ‖b‖ := by
  have na : 0 < ‖a‖ := norm_pos_iff.2 ha
  have nb : 0 < ‖b‖ := norm_pos_iff.2 hb
  have e : ‖a‖⁻¹ • a - ‖b‖⁻¹ • b = ‖b‖⁻¹ • (a - b) + (‖a‖⁻¹ - ‖b‖⁻¹) • a := by
    rw [smul_sub, sub_smul]; abel
  rw [e]; refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos nb]
  have h2 : |‖a‖⁻¹ - ‖b‖⁻¹| * ‖a‖ ≤ ‖a - b‖ / ‖b‖ := by
    have : ‖a‖⁻¹ - ‖b‖⁻¹ = (‖b‖ - ‖a‖) / (‖a‖ * ‖b‖) := by field_simp
    rw [this, abs_div, abs_of_pos (mul_pos na nb)]
    have hr : |‖b‖ - ‖a‖| ≤ ‖a - b‖ := by rw [abs_sub_comm]; exact abs_norm_sub_norm_le a b
    calc |‖b‖ - ‖a‖| / (‖a‖ * ‖b‖) * ‖a‖ = |‖b‖ - ‖a‖| / ‖b‖ := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right hr nb.le
  calc _ ≤ ‖b‖⁻¹ * ‖a - b‖ + ‖a - b‖ / ‖b‖ := by gcongr
    _ = _ := by field_simp; ring


lemma rpow_shift (ρ r F p : ℝ) (hF : 1 ≤ F) (hr : 0 < r) (hρ : r / F ≤ ρ) (hp : 0 ≤ p) :
    ρ ^ (-p) ≤ F ^ p * r ^ (-p) := by
  have h0 : 0 < r / F := by positivity
  calc ρ ^ (-p) ≤ (r / F) ^ (-p) := Real.rpow_le_rpow_of_nonpos h0 hρ (by linarith)
    _ = F ^ p * r ^ (-p) := by
      rw [Real.div_rpow hr.le (by linarith), Real.rpow_neg (by linarith : (0:ℝ) ≤ F)]
      field_simp

lemma vT_int0 (k h A : ℝ) (φ : ℝ → ℂ) (hφ : AEStronglyMeasurable φ volume) (M : ℝ)
    (hM : ∀ t, ‖φ t‖ ≤ M) (x : R2) (hx : h < x 1) :
    Integrable (fun t => kapJ k (x, pt t h) * cT A φ t) volume :=
  GIL.integrable_K (hypT k h A φ hφ M hM) x hx

lemma vT_int1 (k h A : ℝ) (φ : ℝ → ℂ) (hφ : AEStronglyMeasurable φ volume) (M : ℝ)
    (hM : ∀ t, ‖φ t‖ ≤ M) (x : R2) (hx : h < x 1) (u : R2) :
    Integrable (fun t => cT A φ t * Dkap k (pt t h) x u) volume := by
  have hH := hypT k h A φ hφ M hM
  have hne : ∀ t : ℝ, x ≠ pt t h := by
    intro t e; rw [e] at hx; simp [pt] at hx
  have := (GIL.integrable_K1 hH x hx).apply_continuousLinearMap u
  refine this.congr (Eventually.of_forall fun t => ?_)
  have e : GIL.K1 (fun x t => kapJ k (x, pt t h) * cT A φ t) x t =
      cT A φ t • LPG.P1 (kapJ k) (x, pt t h) :=
    fderiv_mul_const (((kapJ_cd k _ (hne t)).comp x (f := fun x => (x, pt t h))
      (by fun_prop)).differentiableAt (by norm_num)) (cT A φ t)
  simp only [e, P1_kapJ k x _ (hne t), ContinuousLinearMap.smul_apply, smul_eq_mul]

theorem vT_somm (k : ℝ) (hk : 0 < k) (h A H : ℝ) (hA : 0 ≤ A) (hH : h + 1 ≤ H) (φ : ℝ → ℂ)
    (hφ : AEStronglyMeasurable φ volume) (M : ℝ) (hM : ∀ t, ‖φ t‖ ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : R2, H ≤ x 1 → 1 ≤ ‖x - pt 0 H‖ →
      ‖vT k h A φ x‖ ≤ C * ‖x - pt 0 H‖ ^ (-(1/2:ℝ)) ∧
      (∀ e : R2, ‖e‖ ≤ 1 → ‖fderiv ℝ (vT k h A φ) x e - Complex.I * k *
          ((inner ℝ (‖x - pt 0 H‖⁻¹ • (x - pt 0 H)) e : ℝ) : ℂ) * vT k h A φ x‖ ≤
        C * ‖x - pt 0 H‖ ^ (-(3/2:ℝ))) := by
  obtain ⟨C0, hC0, hK⟩ := kap_est k hk
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set L := A + (H - h) with hL
  set F := 1 + L with hF
  have F1 : 1 ≤ F := by rw [hF, hL]; linarith
  set B1 := C0 * F ^ (1/2:ℝ)
  set B3 := C0 * F ^ (3/2:ℝ) + 2 * k * L * B1
  have L0 : 0 ≤ L := by rw [hL]; linarith
  have B1n : 0 ≤ B1 := mul_nonneg hC0 (Real.rpow_nonneg (by linarith) _)
  have B3n : 0 ≤ B3 := add_nonneg (mul_nonneg hC0 (Real.rpow_nonneg (by linarith) _))
    (mul_nonneg (mul_nonneg (by positivity) L0) B1n)
  have Pn : ∀ B, 0 ≤ B → 0 ≤ 2 * M * B * (2 * A) := fun B hB =>
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two M0) hB) (by linarith)
  refine ⟨2 * M * B1 * (2 * A) + 2 * M * B3 * (2 * A), add_nonneg (Pn B1 B1n) (Pn B3 B3n),
    fun x hx1 hr1 => ?_⟩
  set c0 : R2 := pt 0 H
  set r := ‖x - c0‖ with hrdef
  have r0 : 0 < r := by linarith
  have hxh : h < x 1 := by linarith
  -- geometry for each source point
  have geo : ∀ t ∈ Set.Icc (-A) A, (pt t h : R2) 1 < x 1 ∧ 1 ≤ ‖x - pt t h‖ ∧
      r / F ≤ ‖x - pt t h‖ ∧ x 1 - (pt t h : R2) 1 ≤ ‖x - pt t h‖ ∧ ‖(x - pt t h) - (x - c0)‖ ≤ L := by
    intro t ht
    have p1 : (pt t h : R2) 1 = h := by simp [pt]
    have hd : x 1 - h ≤ ‖x - pt t h‖ := by
      have := coord1_le (x - pt t h); simp only [PiLp.sub_apply, p1] at this
      exact (le_abs_self _).trans this
    have hyc : ‖(x - pt t h) - (x - c0)‖ ≤ L := by
      have e : (x - pt t h) - (x - c0) = pt (-t) (H - h) := by
        ext i; fin_cases i <;> simp [pt, c0] <;> ring
      rw [e]; refine (norm_pt_le _ _).trans ?_
      rw [abs_neg, abs_of_nonneg (by linarith : (0:ℝ) ≤ H - h), hL]
      have := abs_le.2 ⟨ht.1, ht.2⟩; linarith
    have ρ1 : 1 ≤ ‖x - pt t h‖ := by linarith
    refine ⟨by rw [p1]; exact hxh, ρ1, ?_, by rw [p1]; exact hd, hyc⟩
    have tri : r ≤ ‖x - pt t h‖ + L := by
      have := norm_sub_le_norm_sub_add_norm_sub (x - c0) (x - pt t h) (0:R2)
      have e2 := norm_sub_rev (x - pt t h) (x - c0)
      calc r = ‖x - c0‖ := rfl
        _ ≤ ‖x - pt t h‖ + ‖(x - pt t h) - (x - c0)‖ := by
          have := norm_sub_le (x - pt t h) ((x - pt t h) - (x - c0))
          simp only [sub_sub_cancel] at this; linarith
        _ ≤ _ := by linarith
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have kapb : ∀ t ∈ Set.Icc (-A) A, ‖kapJ k (x, pt t h)‖ ≤ B1 * r ^ (-(1/2:ℝ)) := by
    intro t ht
    obtain ⟨g1, g2, g3, g4, _⟩ := geo t ht
    have := (hK (pt t h) x g1 g2).1
    have ρ0 : 0 < ‖x - pt t h‖ := by linarith
    calc ‖kapJ k (x, pt t h)‖ ≤ C0 * (x 1 - (pt t h : R2) 1) * ‖x - pt t h‖ ^ (-(3/2:ℝ)) := this
      _ ≤ C0 * ‖x - pt t h‖ * ‖x - pt t h‖ ^ (-(3/2:ℝ)) := by gcongr
      _ = C0 * ‖x - pt t h‖ ^ (-(1/2:ℝ)) := by rw [rp_half _ ρ0]; ring
      _ ≤ C0 * (F ^ (1/2:ℝ) * r ^ (-(1/2:ℝ))) := by
          gcongr; exact rpow_shift _ _ _ _ F1 r0 g3 (by norm_num)
      _ = _ := by ring
  refine ⟨?_, ?_⟩
  · have := int_bound A hA (fun t => kapJ k (x, pt t h) * cT A φ t) (2 * M * (B1 * r ^ (-(1/2:ℝ))))
      (fun t => by
        rw [norm_mul, mul_comm]
        exact pw A φ M hM t _ _ (norm_nonneg _) (kapb t))
    calc ‖vT k h A φ x‖ ≤ 2 * M * (B1 * r ^ (-(1/2:ℝ))) * (2 * A) := this
      _ ≤ _ := by
        have : 0 ≤ 2 * M * B3 * (2 * A) * r ^ (-(1/2:ℝ)) := mul_nonneg (Pn B3 B3n) (by positivity)
        nlinarith
  · intro e he
    set ν := inner ℝ (r⁻¹ • (x - c0)) e
    rw [vT_fderiv k h A φ hφ M hM x hxh e]
    have hv : vT k h A φ x = ∫ t, kapJ k (x, pt t h) * cT A φ t := rfl
    rw [hv, ← integral_const_mul, ← integral_sub (vT_int1 k h A φ hφ M hM x hxh e)
      ((vT_int0 k h A φ hφ M hM x hxh).const_mul _)]
    have pt_b : ∀ t ∈ Set.Icc (-A) A, ‖Dkap k (pt t h) x e - Complex.I * k * (ν : ℂ) * kapJ k (x, pt t h)‖ ≤
        B3 * r ^ (-(3/2:ℝ)) := by
      intro t ht
      obtain ⟨g1, g2, g3, g4, g5⟩ := geo t ht
      set ρ := ‖x - pt t h‖
      have ρ0 : 0 < ρ := by linarith
      set νt := inner ℝ (x - pt t h) e / ρ
      have s1 := (hK (pt t h) x g1 g2).2.1 e
      have dν : |νt - ν| ≤ 2 * L / r := by
        have e1 : νt - ν = inner ℝ (ρ⁻¹ • (x - pt t h) - r⁻¹ • (x - c0)) e := by
          rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left]; simp only [νt, ν, real_inner_smul_left]; ring
        rw [e1]
        refine (abs_real_inner_le_norm _ _).trans ?_
        have ud := unit_diff (x - pt t h) (x - c0)
          (by intro z; have : ρ = 0 := (by simp [ρ, z]); linarith)
          (by intro z; have : r = 0 := (by simp [hrdef, z]); linarith)
        calc _ ≤ ‖ρ⁻¹ • (x - pt t h) - r⁻¹ • (x - c0)‖ * 1 := by gcongr
          _ ≤ 2 * ‖(x - pt t h) - (x - c0)‖ / r := by rw [mul_one]; exact ud
          _ ≤ 2 * L / r := by gcongr
      have split : Dkap k (pt t h) x e - Complex.I * k * (ν : ℂ) * kapJ k (x, pt t h) =
          (Dkap k (pt t h) x e - Complex.I * k * (νt : ℂ) * kap k (pt t h) x) +
            Complex.I * k * ((νt - ν : ℝ) : ℂ) * kap k (pt t h) x := by
        simp only [kapJ]; push_cast; ring
      rw [split]
      refine (norm_add_le _ _).trans ?_
      have n2 : ‖Complex.I * k * ((νt - ν : ℝ) : ℂ) * kap k (pt t h) x‖ ≤ k * (2 * L / r) * (B1 * r ^ (-(1/2:ℝ))) := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hk, one_mul]
        exact mul_le_mul (mul_le_mul_of_nonneg_left dν hk.le) (kapb t ht) (norm_nonneg _)
          (mul_nonneg hk.le (div_nonneg (by linarith) r0.le))
      have n1 : ‖Dkap k (pt t h) x e - Complex.I * k * (νt : ℂ) * kap k (pt t h) x‖ ≤ C0 * F ^ (3/2:ℝ) * r ^ (-(3/2:ℝ)) := by
        calc _ ≤ C0 * ρ ^ (-(3/2:ℝ)) * ‖e‖ := s1
          _ ≤ C0 * ρ ^ (-(3/2:ℝ)) * 1 := by gcongr
          _ ≤ C0 * (F ^ (3/2:ℝ) * r ^ (-(3/2:ℝ))) := by
              rw [mul_one]; gcongr; exact rpow_shift _ _ _ _ F1 r0 g3 (by norm_num)
          _ = _ := by ring
      have rr : (2 * L / r) * r ^ (-(1/2:ℝ)) = 2 * L * r ^ (-(3/2:ℝ)) := by
        rw [rp_half r r0]; field_simp
      calc _ ≤ C0 * F ^ (3/2:ℝ) * r ^ (-(3/2:ℝ)) + k * (2 * L / r) * (B1 * r ^ (-(1/2:ℝ))) := add_le_add n1 n2
        _ = B3 * r ^ (-(3/2:ℝ)) := by
          have : k * (2 * L / r) * (B1 * r ^ (-(1/2:ℝ))) = k * B1 * ((2 * L / r) * r ^ (-(1/2:ℝ))) := by ring
          rw [this, rr]; ring
    have := int_bound A hA (fun t => cT A φ t * Dkap k (pt t h) x e -
        Complex.I * k * (ν : ℂ) * (kapJ k (x, pt t h) * cT A φ t)) (2 * M * (B3 * r ^ (-(3/2:ℝ))))
      (fun t => by
        have eq : cT A φ t * Dkap k (pt t h) x e - Complex.I * k * (ν : ℂ) * (kapJ k (x, pt t h) * cT A φ t) =
            cT A φ t * (Dkap k (pt t h) x e - Complex.I * k * (ν : ℂ) * kapJ k (x, pt t h)) := by ring
        rw [eq, norm_mul]
        exact pw A φ M hM t _ _ (norm_nonneg _) (pt_b t))
    calc _ ≤ 2 * M * (B3 * r ^ (-(3/2:ℝ))) * (2 * A) := this
      _ ≤ _ := by
        have : 0 ≤ 2 * M * B1 * (2 * A) * r ^ (-(3/2:ℝ)) := mul_nonneg (Pn B1 B1n) (by positivity)
        nlinarith


lemma coord0_le (z : R2) : |z 0| ≤ ‖z‖ := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  rw [Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (z 1)]

theorem vT_line (k : ℝ) (hk : 0 < k) (h A H : ℝ) (hA : 0 ≤ A) (hH : h + 1 ≤ H) (φ : ℝ → ℂ)
    (hφ : AEStronglyMeasurable φ volume) (M : ℝ) (hM : ∀ t, ‖φ t‖ ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ,
      ‖vT k h A φ (pt s H)‖ ≤ C * (1 + |s|) ^ (-(3/2:ℝ)) ∧
      (∀ e : R2, ‖e‖ ≤ 1 → ‖fderiv ℝ (vT k h A φ) (pt s H) e‖ ≤ C * (1 + |s|) ^ (-(3/2:ℝ))) := by
  obtain ⟨C0, hC0, hK⟩ := kap_est k hk
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set F := 2 + A
  have F1 : 1 ≤ F := by simp only [F]; linarith
  set d := H - h
  have d1 : 1 ≤ d := by simp only [d]; linarith
  set B := C0 * (1 + d) * F ^ (3/2:ℝ)
  have Bn : 0 ≤ B := mul_nonneg (mul_nonneg hC0 (by linarith)) (Real.rpow_nonneg (by linarith) _)
  have Pn : 0 ≤ 2 * M * B * (2 * A) :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two M0) Bn) (by linarith)
  refine ⟨2 * M * B * (2 * A), Pn, fun s => ?_⟩
  set x : R2 := pt s H
  have x1 : x 1 = H := by simp [x, pt]
  have hxh : h < x 1 := by rw [x1]; linarith
  have r0 : 0 < 1 + |s| := by positivity
  have geo : ∀ t ∈ Set.Icc (-A) A, (pt t h : R2) 1 < x 1 ∧ 1 ≤ ‖x - pt t h‖ ∧
      (1 + |s|) / F ≤ ‖x - pt t h‖ ∧ x 1 - (pt t h : R2) 1 = d := by
    intro t ht
    have p1 : (pt t h : R2) 1 = h := by simp [pt]
    have hd : x 1 - h ≤ ‖x - pt t h‖ := by
      have := coord1_le (x - pt t h); simp only [PiLp.sub_apply, p1] at this
      exact (le_abs_self _).trans this
    have h0 : |s - t| ≤ ‖x - pt t h‖ := by
      have := coord0_le (x - pt t h); simp only [PiLp.sub_apply] at this
      simpa [x, pt] using this
    have ρ1 : 1 ≤ ‖x - pt t h‖ := by rw [x1] at hd; linarith
    refine ⟨by rw [p1]; exact hxh, ρ1, ?_, by rw [p1, x1]⟩
    rw [div_le_iff₀ (by linarith)]
    have : |s| ≤ |s - t| + |t| := by
      have := abs_add_le (s - t) t; simpa using this
    have := abs_le.2 ⟨ht.1, ht.2⟩
    simp only [F]; nlinarith
  have kb : ∀ t ∈ Set.Icc (-A) A, ∀ e : R2, ‖e‖ ≤ 1 →
      ‖kapJ k (x, pt t h)‖ ≤ B * (1 + |s|) ^ (-(3/2:ℝ)) ∧
      ‖Dkap k (pt t h) x e‖ ≤ B * (1 + |s|) ^ (-(3/2:ℝ)) := by
    intro t ht e he
    obtain ⟨g1, g2, g3, g4⟩ := geo t ht
    obtain ⟨a1, -, a3⟩ := hK (pt t h) x g1 g2
    have sh := rpow_shift _ _ _ (3/2) F1 r0 g3 (by norm_num)
    have Pρ : 0 ≤ ‖x - pt t h‖ ^ (-(3/2:ℝ)) := by positivity
    constructor
    · calc ‖kapJ k (x, pt t h)‖ ≤ C0 * (x 1 - (pt t h : R2) 1) * ‖x - pt t h‖ ^ (-(3/2:ℝ)) := a1
        _ ≤ C0 * (1 + d) * (F ^ (3/2:ℝ) * (1 + |s|) ^ (-(3/2:ℝ))) := by
            rw [g4]; gcongr; linarith
        _ = _ := by ring
    · calc ‖Dkap k (pt t h) x e‖ ≤ C0 * (1 + (x 1 - (pt t h : R2) 1)) * ‖x - pt t h‖ ^ (-(3/2:ℝ)) * ‖e‖ := a3 e
        _ ≤ C0 * (1 + d) * (F ^ (3/2:ℝ) * (1 + |s|) ^ (-(3/2:ℝ))) * 1 := by
            rw [g4]; gcongr
        _ = _ := by ring
  refine ⟨?_, fun e he => ?_⟩
  · have := int_bound A hA (fun t => kapJ k (x, pt t h) * cT A φ t) (2 * M * (B * (1 + |s|) ^ (-(3/2:ℝ))))
      (fun t => by
        rw [norm_mul, mul_comm]
        exact pw A φ M hM t _ _ (norm_nonneg _) (fun ht => (kb t ht 0 (by simp)).1))
    calc ‖vT k h A φ x‖ ≤ _ := this
      _ = _ := by ring
  · rw [vT_fderiv k h A φ hφ M hM x hxh e]
    have := int_bound A hA (fun t => cT A φ t * Dkap k (pt t h) x e) (2 * M * (B * (1 + |s|) ^ (-(3/2:ℝ))))
      (fun t => by
        rw [norm_mul]
        exact pw A φ M hM t _ _ (norm_nonneg _) (fun ht => (kb t ht e he).2))
    calc _ ≤ _ := this
      _ = _ := by ring






end RLM

end


section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering ComplexConjugate

namespace RLM



lemma pt1 (s y : ℝ) : (pt s y : R2) 1 = y := by simp [pt]

























end RLM

end




section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering ComplexConjugate

namespace RLM


lemma nsq (t b : ℝ) (x : R2) : ‖(pt t b : R2) - x‖ ^ 2 = (x 0 - t) ^ 2 + (x 1 - b) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, pt]; ring













end RLM

end

section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering ComplexConjugate

namespace RLM

/-- `vT` is the half-plane double-layer potential of the truncated density at height `h`. -/
lemma vT_rep0 (k : ℝ) (hk : 0 < k) (h A : ℝ) (φ : ℝ → ℂ) :
    ∀ x ∈ Uplus h, vT k h A φ x = 2 * ∫ t, dPhi_dy2 k x (pt t h) * (Set.Icc (-A) A).indicator φ t := by
  intro x hx
  have hx1 : h < x 1 := hx
  unfold vT
  rw [← integral_const_mul]
  congr 1; funext t
  rw [DPLF.dPhi_dy2_eq_up k hk x h t hx1]
  simp only [kapJ, kap, cT]
  rw [norm_sub_rev, nsq, pt1]
  ring

lemma ind_memLp (A : ℝ) (φ : ℝ → ℂ) (hφ : AEStronglyMeasurable φ volume) (M : ℝ)
    (hM : ∀ t, ‖φ t‖ ≤ M) : MemLp ((Set.Icc (-A) A).indicator φ) ⊤ volume :=
  memLp_top_of_bound (hφ.indicator measurableSet_Icc) M (Eventually.of_forall fun t => by
    by_cases ht : t ∈ Set.Icc (-A) A
    · rw [Set.indicator_of_mem ht]; exact hM t
    · rw [Set.indicator_of_notMem ht, norm_zero]; exact (norm_nonneg _).trans (hM t))

/-- **P4 for the truncated field**: for `x` above `Γ_b` and any `z` below it,
`∫_{Γ_b} (vT ∂₂G - G ∂₂vT) = vT(x)` with `G = Φ(·,x) - Φ(·,z)`. -/
theorem vT_rep_line (k : ℝ) (hk : 0 < k) (h A b : ℝ) (hA : 0 ≤ A) (hb : h + 1 ≤ b) (φ : ℝ → ℂ)
    (hφ : AEStronglyMeasurable φ volume) (M : ℝ) (hM : ∀ t, ‖φ t‖ ≤ M) (x z : R2) (hx : b < x 1)
    (hz : z 1 < b) :
    ∫ t, GF (vT k h A φ) (fun y => Phi k y x - Phi k y z) (pt 0 1) (pt t b) = vT k h A φ x := by
  obtain ⟨C, C0, sV⟩ := vT_somm k hk h A b hA hb φ hφ M hM
  obtain ⟨CV, CV0, hl⟩ := vT_line k hk h A b hA hb φ hφ M hM
  have ne : ‖(pt 0 1 : R2)‖ ≤ 1 := (norm_pt_le 0 1).trans (by simp)
  exact rep_line k hk h b C CV (by linarith) C0 (vT k h A φ) (vT_cd k h A φ hφ M hM)
    (vT_helm k h A φ hφ M hM) (fun y hy hr => sV y hy hr)
    (fun y hy => RLU.uprc_raise k hk h _ (ind_memLp A φ hφ M hM) _ (vT_rep0 k hk h A φ) b
      (by linarith) y hy)
    (fun s => ⟨(hl s).1, (hl s).2 _ ne⟩) x z hx hz

end RLM

end




























end RSSD

open RSSD in
theorem solution : type_of% @RSSD.RLM.vT_rep_line := @RSSD.RLM.vT_rep_line
