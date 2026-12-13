-- Prove2me | solution 1 for RSSD.RLM.w_bdry_rep
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T13:15:16.193383+00:00
-- url     : https://prove2.me/submissions/d0c872e4-4290-4cb2-b61e-95a7df1ab9e0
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
import Theorems.hex_3a.hex_20.Thm_RSSD_RLM_vT_rep_line
import Theorems.hex_5b.hex_92.Thm_RSSD_RLM_dir_rep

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



lemma integrable_wt (s : ℝ) : Integrable (wt s) volume := by
  have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 3 / 2)
    (by simp; norm_num)
  have h2 := h.comp_sub_right s
  refine h2.congr (Filter.Eventually.of_forall fun t => ?_)
  simp only [wt, Real.norm_eq_abs, abs_sub_comm t s]

lemma wt_nonneg (s t : ℝ) : 0 ≤ wt s t := by unfold wt; positivity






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






lemma norm_pt_le (a b : ℝ) : ‖(pt a b : R2)‖ ≤ |a| + |b| := by
  have : (pt a b : R2) = a • pt 1 0 + b • pt 0 1 := by ext i; fin_cases i <;> simp [pt]
  rw [this]; refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  have h1 : ‖(pt 1 0 : R2)‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [pt, Fin.sum_univ_two]
  have h2 : ‖(pt 0 1 : R2)‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [pt, Fin.sum_univ_two]
  rw [h1, h2]; simp



lemma rpow_shift (ρ r F p : ℝ) (hF : 1 ≤ F) (hr : 0 < r) (hρ : r / F ≤ ρ) (hp : 0 ≤ p) :
    ρ ^ (-p) ≤ F ^ p * r ^ (-p) := by
  have h0 : 0 < r / F := by positivity
  calc ρ ^ (-p) ≤ (r / F) ^ (-p) := Real.rpow_le_rpow_of_nonpos h0 hρ (by linarith)
    _ = F ^ p * r ^ (-p) := by
      rw [Real.div_rpow hr.le (by linarith), Real.rpow_neg (by linarith : (0:ℝ) ≤ F)]
      field_simp





lemma coord0_le (z : R2) : |z 0| ≤ ‖z‖ := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  rw [Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (z 1)]







end RLM

end

section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering ComplexConjugate

namespace RLM


lemma pt_dec (x y : ℝ) : (pt x y : R2) = x • pt 1 0 + y • pt 0 1 := by
  ext i; fin_cases i <;> simp [pt]








end RLM

end

section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering ComplexConjugate

namespace RLM

lemma f_le_fsup (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (s : ℝ) : f s ≤ fsup f := by
  obtain ⟨C, hC⟩ := hf.2.2.1
  exact le_ciSup ⟨C, by rintro _ ⟨t, rfl⟩; exact (le_abs_self _).trans (hC t)⟩ s


lemma pt0 (s y : ℝ) : (pt s y : R2) 0 = s := by simp [pt]
lemma pt1 (s y : ℝ) : (pt s y : R2) 1 = y := by simp [pt]

























end RLM

end


section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering ComplexConjugate

namespace RLM

lemma phi_fd (k : ℝ) (hk : 0 < k) (z y : R2) (hy : y ≠ z) :
    HasFDerivAt (fun y' => Phi k y' z)
      ((innerSL ℝ (y - z)).smulRight (2 * Qp1 k (‖y - z‖ ^ 2))) y := by
  have h1 := (hasFDerivAt_Qpn k (y - z) (sub_ne_zero.2 hy)).comp y ((hasFDerivAt_id y).sub_const z)
  have e : ((innerSL ℝ (y - z)).smulRight (2 * Qp1 k (‖y - z‖ ^ 2))).comp
      (ContinuousLinearMap.id ℝ R2) = (innerSL ℝ (y - z)).smulRight (2 * Qp1 k (‖y - z‖ ^ 2)) := by
    ext; simp
  rw [e] at h1
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hy] with y' hy'
  exact phi_eq_Qp k hk y' z hy'

lemma qp_bound (k : ℝ) (a : ℝ) (ha : 0 < a) : ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Icc a 1,
    ‖Qp k s‖ ≤ B ∧ ‖Qp1 k s‖ ≤ B := by
  have c0 : ContinuousOn (Qp k) (Icc a 1) := fun s hs =>
    (hasDerivAt_Qp k s (by linarith [hs.1])).continuousAt.continuousWithinAt
  have c1 : ContinuousOn (Qp1 k) (Icc a 1) :=
    (Qp1_cd k).continuousOn.mono (fun s hs => show 0 < s by linarith [hs.1])
  obtain ⟨B0, hB0⟩ := isCompact_Icc.exists_bound_of_continuousOn c0
  obtain ⟨B1, hB1⟩ := isCompact_Icc.exists_bound_of_continuousOn c1
  refine ⟨|B0| + |B1|, by positivity, fun s hs => ⟨(hB0 s hs).trans ?_, (hB1 s hs).trans ?_⟩⟩
  · linarith [le_abs_self B0, abs_nonneg B1]
  · linarith [le_abs_self B1, abs_nonneg B0]


end RLM

end

section

open MeasureTheory
open MeasureTheory Filter Topology InnerProductSpace
open MeasureTheory Filter Topology InnerProductSpace Set
open MeasureTheory Metric Filter Topology
open MeasureTheory Metric Filter Topology InnerProductSpace
open RoughSurfaceScattering
namespace RLU



















lemma contDiff_powerSeries (c : ℕ → ℝ)
    (hc : ∀ r : ℝ, 0 ≤ r → Summable fun n => |c n| * r ^ n) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun t : ℝ => ∑' n, c n * t ^ n) := by
  set p := FormalMultilinearSeries.ofScalars ℝ c
  have hrad : p.radius = ⊤ := by
    refine p.radius_eq_top_of_summable_norm fun r => ?_
    refine ((hc r r.2)).congr fun n => ?_
    rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs]
  have hps := p.hasFPowerSeriesOnBall (by rw [hrad]; exact ENNReal.zero_lt_top)
  have han : AnalyticOnNhd ℝ p.sum Set.univ := by
    intro y _
    exact hps.analyticAt_of_mem (by rw [hrad]; simp)
  have hsum : p.sum = fun t : ℝ => ∑' n, c n * t ^ n := by
    funext t
    simp only [FormalMultilinearSeries.sum, p, FormalMultilinearSeries.ofScalars_apply_eq,
      smul_eq_mul]
  rw [← hsum]
  exact han.contDiff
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

lemma contDiff_PJ {n : WithTop ℕ∞} : ContDiff ℝ n PJ := by
  refine contDiff_powerSeries cJ (fun r hr => ?_)
  refine (Real.summable_pow_div_factorial r).of_nonneg_of_le (fun n => by positivity) fun n => ?_
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [cJ, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity),
    div_mul_eq_mul_div, one_mul]
  exact div_le_div_of_nonneg_left (by positivity) hf (fact_sq_ge n)

lemma contDiff_PS {n : WithTop ℕ∞} : ContDiff ℝ n PS := by
  refine contDiff_powerSeries cS (fun r hr => ?_)
  refine (Real.summable_pow_div_factorial r).of_nonneg_of_le (fun n => by positivity) fun n => ?_
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hH := harmonic_le_self (n + 1)
  have hH0 := harmonic_nonneg' (n + 1)
  have hfs : ((n + 1).factorial : ℝ) = (n + 1) * n.factorial := by
    push_cast [Nat.factorial_succ]; ring
  rw [cS, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hH0,
    abs_of_pos (by positivity), hfs]
  have hn1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
  push_cast at hH hn1 ⊢
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hf]
  have h1 : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr n.factorial_ne_zero
  have hr0 : 0 ≤ r ^ n := by positivity
  have ha : (harmonic (n + 1) : ℝ) * n.factorial ≤ (n + 1) * n.factorial :=
    mul_le_mul_of_nonneg_right hH (by positivity)
  have hx1 : (1 : ℝ) ≤ (n + 1) * n.factorial := by nlinarith
  have hb : ((n : ℝ) + 1) * n.factorial ≤ ((n + 1) * n.factorial) ^ 2 := by nlinarith
  have : (harmonic (n + 1) : ℝ) * n.factorial ≤ ((n + 1) * n.factorial) ^ 2 := ha.trans hb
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




lemma contDiff_tq (k : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (tq k) := by
  have : tq k = fun y : R2 => (k ^ 2 / 4) * ‖y‖ ^ 2 := by
    funext y; unfold tq; ring
  rw [this]
  exact contDiff_const.mul (contDiff_norm_sq ℝ)

lemma contDiff_bF (k : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (bF k) := by
  have h1 : ContDiff ℝ n (fun y : R2 => (PJ (tq k y) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_PJ.comp (contDiff_tq k))
  have h2 : ContDiff ℝ n (fun y : R2 =>
      (((1 / (2 * Real.pi)) * (tq k y * PS (tq k y)) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul ((contDiff_tq k).mul (contDiff_PS.comp (contDiff_tq k))))
  exact (contDiff_const.mul h1).sub h2

lemma aF_zero (k : ℝ) : aF k 0 = 1 := by
  simp only [aF, tq, norm_zero, mul_zero, zero_div]
  norm_num [PJ, cJ]
  rw [tsum_eq_single 0]
  · simp
  · intro m hm; simp [zero_pow hm]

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









lemma contDiff_bG (k : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (bG k) := by
  unfold bG
  by_cases hk : k = 0
  · simp only [hk, if_true]; exact contDiff_const
  · simp only [hk, if_false]; exact contDiff_bF k

lemma aF_eq (k : ℝ) (w : R2) : aF k w = (PJ (k ^ 2 / 4 * ‖w‖ ^ 2) : ℂ) := by
  unfold aF tq; congr 2; ring


lemma phi_decomp' (k : ℝ) (hk : 0 ≤ k) (x z : R2) (hx : x ≠ z) :
    Phi k x z = aF k (x - z) * Phi 0 x z + bG k (x - z) := by
  rcases hk.lt_or_eq with hk | hk
  · rw [phi_decomp k hk x z hx]; simp [bG, hk.ne']
  · subst hk
    have : aF 0 (x - z) = 1 := by
      rw [aF_eq, ← aF_zero 0, aF_eq]; simp
    simp [this, bG]
























































lemma phi0_contDiffOn2 (z : R2) :
    ContDiffOn ℝ 2 (fun x' : R2 => Phi 0 x' z) {x | x ≠ z} := by
  intro x hx
  have hx' : x - z ≠ 0 := sub_ne_zero.mpr hx
  have hn : ContDiffAt ℝ 2 (fun x' : R2 => ‖x' - z‖) x :=
    (contDiffAt_norm ℝ hx').comp x ((contDiffAt_id).sub contDiffAt_const)
  have hpos : 0 < ‖x - z‖ := norm_pos_iff.mpr hx'
  have hinv : ContDiffAt ℝ 2 (fun x' : R2 => 1 / ‖x' - z‖) x := by
    have := (contDiffAt_inv ℝ hpos.ne').comp x hn
    simpa [one_div, Function.comp_def] using this
  have hlog : ContDiffAt ℝ 2 (fun x' : R2 => Real.log (1 / ‖x' - z‖)) x :=
    (Real.contDiffAt_log.mpr (by positivity)).comp x hinv
  have hreal : ContDiffAt ℝ 2
      (fun x' : R2 => 1 / (2 * Real.pi) * Real.log (1 / ‖x' - z‖)) x :=
    contDiffAt_const.mul hlog
  have hc : ContDiffAt ℝ 2
      (fun x' : R2 => ((1 / (2 * Real.pi) * Real.log (1 / ‖x' - z‖) : ℝ) : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x hreal
  simpa [Phi] using hc.contDiffWithinAt

lemma phi_contDiffOn2 (k : ℝ) (hk : 0 ≤ k) (z : R2) :
    ContDiffOn ℝ 2 (fun x => Phi k x z) {x | x ≠ z} := by
  have hs : ContDiff ℝ 2 (fun x : R2 => x - z) := contDiff_id.sub contDiff_const
  have haF : ContDiff ℝ 2 (aF k) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_PJ.comp (contDiff_tq k))
  have h1 : ContDiffOn ℝ 2 (fun x => aF k (x - z) * Phi 0 x z + bG k (x - z)) {x | x ≠ z} :=
    ((haF.comp hs).contDiffOn.mul (phi0_contDiffOn2 z)).add ((contDiff_bG k).comp hs).contDiffOn
  exact h1.congr fun x hx => phi_decomp' k hk x z hx






























lemma memLp_top_ae_bound {φ : ℝ → ℂ} (hφ : MemLp φ ⊤ volume) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂volume, ‖φ t‖ ≤ M := by
  refine ⟨(eLpNormEssSup φ volume).toReal, ENNReal.toReal_nonneg, ?_⟩
  have hfin : eLpNormEssSup φ volume ≠ ⊤ := by
    have := hφ.2; rw [eLpNorm_exponent_top] at this; exact this.ne
  filter_upwards [ae_le_eLpNormEssSup (f := φ) (μ := volume)] with t ht
  rw [← ofReal_norm_eq_enorm] at ht
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp ht




end RLU

end

section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering ComplexConjugate

namespace RLM

lemma pt_line_cont (b : ℝ) : Continuous fun t : ℝ => (pt t b : R2) := by
  have : (fun t : ℝ => (pt t b : R2)) = fun t => t • pt 1 0 + b • pt 0 1 := funext fun t => pt_dec t b
  rw [this]; fun_prop

lemma nsq (t b : ℝ) (x : R2) : ‖(pt t b : R2) - x‖ ^ 2 = (x 0 - t) ^ 2 + (x 1 - b) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, pt]; ring

lemma phi_bdd (k : ℝ) (hk : 0 < k) (d : ℝ) (hd : 0 < d) : ∃ M : ℝ, 0 ≤ M ∧ ∀ y z : R2, d ≤ ‖y - z‖ →
    ‖Phi k y z‖ ≤ M ∧ ‖fderiv ℝ (fun y => Phi k y z) y‖ ≤ M := by
  obtain ⟨C1, hC1, hrad⟩ := radial k hk
  obtain ⟨B, hB0, hB⟩ := qp_bound k (min (d ^ 2) 1) (lt_min (by positivity) one_pos)
  refine ⟨C1 + (k + 1) * C1 + B + 2 * B, by positivity, fun y z hyz => ?_⟩
  set ρ := ‖y - z‖
  have ρ0 : 0 < ρ := by linarith
  have hne : y ≠ z := fun e => by
    have : ρ = 0 := by simp [ρ, e]
    linarith
  rw [(phi_fd k hk z y hne).fderiv, phi_eq_Qp k hk y z hne]
  have hn : ‖(innerSL ℝ (y - z)).smulRight (2 * Qp1 k (ρ ^ 2))‖ = ρ * ‖2 * Qp1 k (ρ ^ 2)‖ := by
    rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]
  rw [hn]
  by_cases h1 : 1 ≤ ρ
  · obtain ⟨q1, q2⟩ := hrad ρ h1
    have r1 : ρ ^ (-(1/2:ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
    have r3 : ρ ^ (-(3/2:ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
    have a1 : ‖Qp k (ρ ^ 2)‖ ≤ C1 := q1.trans (by nlinarith)
    have a2 : ρ * ‖2 * Qp1 k (ρ ^ 2)‖ ≤ (k + 1) * C1 := by
      have e : ρ * ‖2 * Qp1 k (ρ ^ 2)‖ = ‖2 * (ρ : ℂ) * Qp1 k (ρ ^ 2)‖ := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ρ0]; ring
      rw [e]
      have := norm_sub_le (2 * (ρ : ℂ) * Qp1 k (ρ ^ 2) - Complex.I * k * Qp k (ρ ^ 2)) (-(Complex.I * k * Qp k (ρ ^ 2)))
      have hI : ‖Complex.I * (k : ℂ) * Qp k (ρ ^ 2)‖ = k * ‖Qp k (ρ ^ 2)‖ := by
        rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk, one_mul]
      rw [sub_neg_eq_add, sub_add_cancel, norm_neg, hI] at this
      nlinarith
    constructor <;> nlinarith
  · push_neg at h1
    have hs : ρ ^ 2 ∈ Icc (min (d ^ 2) 1) 1 :=
      ⟨(min_le_left _ _).trans (pow_le_pow_left₀ hd.le hyz 2), by nlinarith⟩
    obtain ⟨b0, b1⟩ := hB _ hs
    rw [norm_mul, Complex.norm_two]
    constructor <;> nlinarith [mul_nonneg hk.le hC1]





lemma dist_line (t b : ℝ) (w : R2) : |b - w 1| ≤ ‖(pt t b : R2) - w‖ := by
  have := coord1_le ((pt t b : R2) - w); simpa [pt] using this

lemma phi_cd (k : ℝ) (hk : 0 < k) (w : R2) (U : Set R2) (hU : ∀ y ∈ U, y ≠ w) :
    ContDiffOn ℝ 2 (fun y => Phi k y w) U :=
  (RLU.phi_contDiffOn2 k hk.le w).mono fun y hy => hU y hy


/-- bound for a difference of two fundamental solutions away from both sources -/
lemma diff_bdd (k : ℝ) (hk : 0 < k) (d : ℝ) (hd : 0 < d) : ∃ M : ℝ, 0 ≤ M ∧ ∀ y z1 z2 : R2,
    d ≤ ‖y - z1‖ → d ≤ ‖y - z2‖ →
    ‖Phi k y z1 - Phi k y z2‖ ≤ M ∧ ‖fderiv ℝ (fun y => Phi k y z1 - Phi k y z2) y‖ ≤ M := by
  obtain ⟨M, hM0, hM⟩ := phi_bdd k hk d hd
  refine ⟨2 * M, by positivity, fun y z1 z2 h1 h2 => ?_⟩
  have n1 : y ≠ z1 := fun e => by rw [e, sub_self, norm_zero] at h1; linarith
  have n2 : y ≠ z2 := fun e => by rw [e, sub_self, norm_zero] at h2; linarith
  obtain ⟨a1, b1⟩ := hM y z1 h1
  obtain ⟨a2, b2⟩ := hM y z2 h2
  have hf : fderiv ℝ (fun y => Phi k y z1 - Phi k y z2) y =
      fderiv ℝ (fun y => Phi k y z1) y - fderiv ℝ (fun y => Phi k y z2) y :=
    fderiv_sub (phi_fd k hk z1 y n1).differentiableAt (phi_fd k hk z2 y n2).differentiableAt
  rw [hf]
  exact ⟨(norm_sub_le _ _).trans (by linarith), (norm_sub_le _ _).trans (by linarith)⟩




end RLM

end


section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering ComplexConjugate

namespace RLM

lemma wt_shift (s s' t : ℝ) (hs : |s - s'| ≤ 1) : LPG.wt s t ≤ 2 ^ (3/2:ℝ) * LPG.wt s' t := by
  unfold LPG.wt
  refine rpow_shift _ _ 2 (3/2) (by norm_num) (by positivity) ?_ (by norm_num)
  have : |s' - t| ≤ |s - t| + 1 := by
    have := abs_sub_le s' s t; rw [abs_sub_comm s' s] at this; linarith
  linarith [abs_nonneg (s - t)]

/-- kernel bounds in a horizontal band above `Γ_h` -/
lemma kern (k : ℝ) (hk : 0 < k) (h X : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : R2) (t : ℝ), h + 1 ≤ x 1 → x 1 ≤ X →
    ‖kap k (pt t h) x‖ ≤ C * LPG.wt (x 0) t ∧ ‖Dkap k (pt t h) x‖ ≤ C * LPG.wt (x 0) t := by
  obtain ⟨C, C0, hC⟩ := kap_est k hk
  set D := |X - h|
  refine ⟨C * D * 2 ^ (3/2:ℝ) + C * (1 + D) * 2 ^ (3/2:ℝ), by positivity, fun x t h1 h2 => ?_⟩
  set y : R2 := pt t h
  have y1 : y 1 = h := pt1 t h
  have y0 : y 0 = t := pt0 t h
  set ρ := ‖x - y‖
  have c1 := coord1_le (x - y); have c0 := coord0_le (x - y)
  simp only [PiLp.sub_apply, y1, y0] at c1 c0
  have hρ1 : 1 ≤ ρ := by have := le_abs_self (x 1 - h); simp only [ρ]; linarith
  have hd : x 1 - h ≤ D := by simp only [D]; have := le_abs_self (X - h); linarith
  obtain ⟨a, -, c⟩ := hC y x (by rw [y1]; linarith) hρ1
  have sh : ρ ^ (-(3/2:ℝ)) ≤ 2 ^ (3/2:ℝ) * LPG.wt (x 0) t := by
    unfold LPG.wt
    refine rpow_shift _ _ 2 (3/2) (by norm_num) (by positivity) ?_ (by norm_num)
    have : |x 0 - t| ≤ ρ := c0
    linarith
  have r0 : 0 ≤ ρ ^ (-(3/2:ℝ)) := Real.rpow_nonneg (by linarith) _
  have w0 := LPG.wt_nonneg (x 0) t
  have p0 : (0:ℝ) ≤ 2 ^ (3/2:ℝ) := by positivity
  rw [y1] at a c
  constructor
  · refine a.trans ?_
    calc C * (x 1 - h) * ρ ^ (-(3/2:ℝ)) ≤ C * D * (2 ^ (3/2:ℝ) * LPG.wt (x 0) t) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hd C0) sh r0 (by positivity)
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg C0 (by linarith : (0:ℝ) ≤ 1 + D)) (mul_nonneg p0 w0)]
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => (c u).trans ?_
    have : C * (1 + (x 1 - h)) * ρ ^ (-(3/2:ℝ)) ≤ C * (1 + D) * (2 ^ (3/2:ℝ) * LPG.wt (x 0) t) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) C0) sh r0 (by positivity)
    have hD : 0 ≤ C * D * (2 ^ (3/2:ℝ) * LPG.wt (x 0) t) := by positivity
    nlinarith [norm_nonneg u]

lemma kap_cont (k h : ℝ) (x : R2) (hx : h < x 1) : Continuous fun t : ℝ => kap k (pt t h) x := by
  have lc := line_cont' h
  have hne : ∀ t : ℝ, x ≠ pt t h := fun t e => by rw [e, pt1] at hx; exact lt_irrefl _ hx
  exact continuous_iff_continuousAt.2 fun t => ((kapJ_cd k (x, pt t h) (hne t)).continuousAt).comp
    (f := fun s : ℝ => (x, pt s h)) (by fun_prop)

lemma Dkap_cont (k h : ℝ) (x : R2) (hx : h < x 1) : Continuous fun t : ℝ => Dkap k (pt t h) x := by
  have lc := line_cont' h
  have hne : ∀ t : ℝ, x ≠ pt t h := fun t e => by rw [e, pt1] at hx; exact lt_irrefl _ hx
  have e : (fun t : ℝ => Dkap k (pt t h) x) = fun t => LPG.P1 (kapJ k) (x, pt t h) := funext fun t =>
    ((hasFDerivAt_kap k (pt t h) x (hne t)).fderiv).symm
  rw [e]
  exact continuous_iff_continuousAt.2 fun t =>
    ((LPG.contDiffAt_P1 (kapJ k) _ (kapJ_cd k (x, pt t h) (hne t))).continuousAt).comp
      (f := fun s : ℝ => (x, pt s h)) (by fun_prop)

lemma cT_eq (A : ℝ) (φ : ℝ → ℂ) (t : ℝ) (ht : |t| ≤ A) : cT A φ t = 2 * φ t := by
  simp [cT, Set.indicator_of_mem (show t ∈ Set.Icc (-A) A from abs_le.1 ht)]

lemma cT_le' (A : ℝ) (φ : ℝ → ℂ) (M : ℝ) (hM : ∀ t, ‖φ t‖ ≤ M) (t : ℝ) : ‖cT A φ t‖ ≤ 2 * M := by
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine (cT_le A φ M hM t).trans ?_
  have : (Set.Icc (-A) A).indicator (fun _ => (1:ℝ)) t ≤ 1 :=
    Set.indicator_le_self' (fun _ _ => zero_le_one) t |>.trans (le_refl _)
  nlinarith [Set.indicator_nonneg (fun _ _ => zero_le_one) t (s := Set.Icc (-A) A) (f := fun _ => (1:ℝ))]

lemma cT_tend (φ : ℝ → ℂ) (t : ℝ) : Tendsto (fun A => cT A φ t) atTop (𝓝 (2 * φ t)) :=
  tendsto_const_nhds.congr' (by filter_upwards [eventually_ge_atTop |t|] with A hA; exact (cT_eq A φ t hA).symm)

theorem vT_tend (k : ℝ) (hk : 0 < k) (h : ℝ) (φ : ℝ → ℂ) (hφ : AEStronglyMeasurable φ volume) (M : ℝ)
    (hM : ∀ t, ‖φ t‖ ≤ M) (x : R2) (hx : h + 1 ≤ x 1) :
    Tendsto (fun A => vT k h A φ x) atTop (𝓝 (∫ t, kap k (pt t h) x * (2 * φ t))) ∧
    ∀ e : R2, Tendsto (fun A => fderiv ℝ (vT k h A φ) x e) atTop
      (𝓝 (∫ t, 2 * φ t * Dkap k (pt t h) x e)) := by
  obtain ⟨C, C0, hC⟩ := kern k hk h (x 1)
  have hx' : h < x 1 := by linarith
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have mc : ∀ A, AEStronglyMeasurable (cT A φ) volume := fun A => (hφ.indicator measurableSet_Icc).const_mul 2
  constructor
  · unfold vT
    refine tendsto_integral_filter_of_dominated_convergence (fun t => C * LPG.wt (x 0) t * (2 * M))
      (Eventually.of_forall fun A => (kap_cont k h x hx').aestronglyMeasurable.mul (mc A))
      (Eventually.of_forall fun A => Eventually.of_forall fun t => ?_)
      (((LPG.integrable_wt (x 0)).const_mul C).mul_const _)
      (Eventually.of_forall fun t => (cT_tend φ t).const_mul _)
    show ‖kap k (pt t h) x * cT A φ t‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (hC x t hx le_rfl).1 (cT_le' A φ M hM t) (norm_nonneg _)
      (mul_nonneg C0 (LPG.wt_nonneg _ _))
  · intro e
    have he : ∀ A, fderiv ℝ (vT k h A φ) x e = ∫ t, cT A φ t * Dkap k (pt t h) x e := fun A =>
      vT_fderiv k h A φ hφ M hM x hx' e
    simp only [he]
    refine tendsto_integral_filter_of_dominated_convergence (fun t => 2 * M * (C * LPG.wt (x 0) t * ‖e‖))
      (Eventually.of_forall fun A => (mc A).mul
        ((Dkap_cont k h x hx').clm_apply continuous_const).aestronglyMeasurable)
      (Eventually.of_forall fun A => Eventually.of_forall fun t => ?_)
      ((((LPG.integrable_wt (x 0)).const_mul C).mul_const _).const_mul _)
      (Eventually.of_forall fun t => (cT_tend φ t).mul_const _)
    rw [norm_mul]
    refine mul_le_mul (cT_le' A φ M hM t) (((Dkap k (pt t h) x).le_opNorm e).trans
      (mul_le_mul_of_nonneg_right (hC x t hx le_rfl).2 (norm_nonneg _))) (norm_nonneg _) (by linarith)

lemma int_wt (s : ℝ) : ∫ t, LPG.wt s t = ∫ u : ℝ, (1 + |u|) ^ (-(3/2:ℝ)) := by
  have := integral_sub_left_eq_self (fun u : ℝ => (1 + |u|) ^ (-(3/2:ℝ))) (μ := volume) s
  simpa [LPG.wt] using this

theorem vT_unif (k : ℝ) (hk : 0 < k) (h X : ℝ) (φ : ℝ → ℂ) (hφ : AEStronglyMeasurable φ volume) (M : ℝ)
    (hM : ∀ t, ‖φ t‖ ≤ M) : ∃ K : ℝ, ∀ (A : ℝ) (x : R2), h + 1 ≤ x 1 → x 1 ≤ X →
      ‖vT k h A φ x‖ ≤ K ∧ ‖fderiv ℝ (vT k h A φ) x (pt 0 1)‖ ≤ K := by
  obtain ⟨C, C0, hC⟩ := kern k hk h X
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set I := ∫ u : ℝ, (1 + |u|) ^ (-(3/2:ℝ))
  have ne : ‖(pt 0 1 : R2)‖ ≤ 1 := (norm_pt_le 0 1).trans (by simp)
  refine ⟨2 * M * C * I, fun A x h1 h2 => ⟨?_, ?_⟩⟩
  · unfold vT
    refine (norm_integral_le_of_norm_le (((LPG.integrable_wt (x 0)).const_mul C).const_mul (2 * M))
      (Eventually.of_forall fun t => ?_)).trans (le_of_eq ?_)
    · show ‖kap k (pt t h) x * cT A φ t‖ ≤ _
      rw [norm_mul, mul_comm]
      have := mul_le_mul (cT_le' A φ M hM t) (hC x t h1 h2).1 (norm_nonneg _) (by linarith)
      linarith
    · rw [integral_const_mul, integral_const_mul, int_wt]; ring
  · rw [vT_fderiv k h A φ hφ M hM x (by linarith)]
    refine (norm_integral_le_of_norm_le (((LPG.integrable_wt (x 0)).const_mul C).const_mul (2 * M))
      (Eventually.of_forall fun t => ?_)).trans (le_of_eq ?_)
    · rw [norm_mul]
      refine mul_le_mul (cT_le' A φ M hM t) (((Dkap k (pt t h) x).le_opNorm _).trans ?_) (norm_nonneg _)
        (by linarith)
      have := (hC x t h1 h2).2
      have w0 := LPG.wt_nonneg (x 0) t
      nlinarith [norm_nonneg (Dkap k (pt t h) x)]
    · rw [integral_const_mul, integral_const_mul, int_wt]; ring


theorem Wf_fd (k : ℝ) (hk : 0 < k) (h : ℝ) (φ : ℝ → ℂ) (hφ : AEStronglyMeasurable φ volume) (M : ℝ)
    (hM : ∀ t, ‖φ t‖ ≤ M) (x0 : R2) (hx0 : h + 2 ≤ x0 1) (e : R2) :
    fderiv ℝ (Wf k h φ) x0 e = ∫ t, 2 * φ t * Dkap k (pt t h) x0 e := by
  obtain ⟨C, C0, hC⟩ := kern k hk h (x0 1 + 1)
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hb : ∀ x ∈ Metric.ball x0 1, h + 1 ≤ x 1 ∧ x 1 ≤ x0 1 + 1 ∧ |x 0 - x0 0| ≤ 1 := fun x hx => by
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have c1 := coord1_le (x - x0); have c0 := coord0_le (x - x0)
    simp only [PiLp.sub_apply] at c1 c0
    have := abs_le.1 (c1.trans hx.le)
    exact ⟨by linarith, by linarith, c0.trans hx.le⟩
  have mφ : AEStronglyMeasurable (fun t => 2 * φ t) volume := hφ.const_mul 2
  have bnd : ∀ x ∈ Metric.ball x0 1, ∀ t, ‖(2 * φ t) • Dkap k (pt t h) x‖ ≤
      2 * M * (C * (2 ^ (3/2:ℝ) * LPG.wt (x0 0) t)) := fun x hx t => by
    obtain ⟨h1, h2, h3⟩ := hb x hx
    rw [norm_smul, norm_mul, Complex.norm_two]
    refine mul_le_mul (by linarith [hM t]) ((hC x t h1 h2).2.trans
      (mul_le_mul_of_nonneg_left (wt_shift _ _ t h3) C0)) (norm_nonneg _) (by linarith)
  have I0 : Integrable (fun t => 2 * M * (C * (2 ^ (3/2:ℝ) * LPG.wt (x0 0) t))) :=
    (((LPG.integrable_wt (x0 0)).const_mul _).const_mul C).const_mul _
  have x0b : x0 ∈ Metric.ball x0 1 := Metric.mem_ball_self one_pos
  have hint' : Integrable (fun t => (2 * φ t) • Dkap k (pt t h) x0) :=
    I0.mono' (mφ.smul (Dkap_cont k h x0 (by linarith)).aestronglyMeasurable)
      (Eventually.of_forall (bnd x0 x0b))
  have hF := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume) (x₀ := x0)
    (F := fun x t => kap k (pt t h) x * (2 * φ t))
    (F' := fun x t => (2 * φ t) • Dkap k (pt t h) x) (Metric.isOpen_ball.mem_nhds x0b)
    (by
      filter_upwards [Metric.isOpen_ball.mem_nhds x0b] with x hx
      exact (kap_cont k h x (by linarith [(hb x hx).1])).aestronglyMeasurable.mul mφ)
    (by
      obtain ⟨h1, h2, -⟩ := hb x0 x0b
      refine (((LPG.integrable_wt (x0 0)).const_mul C).const_mul (2 * M)).mono'
        ((kap_cont k h x0 (by linarith)).aestronglyMeasurable.mul mφ) (Eventually.of_forall fun t => ?_)
      rw [norm_mul, norm_mul, Complex.norm_two, mul_comm]
      exact mul_le_mul (by linarith [hM t]) (hC x0 t h1 h2).1 (norm_nonneg _) (by linarith))
    (mφ.smul (Dkap_cont k h x0 (by linarith)).aestronglyMeasurable)
    (Eventually.of_forall fun t x hx => bnd x hx t) I0
    (Eventually.of_forall fun t x hx => by
      have hne : x ≠ pt t h := fun e' => by
        have := (hb x hx).1; rw [e', pt1] at this; linarith
      exact (hasFDerivAt_kap k (pt t h) x hne).mul_const (2 * φ t))
  have hW : Wf k h φ = fun x => ∫ t, kap k (pt t h) x * (2 * φ t) := rfl
  rw [hW, hF.fderiv, ContinuousLinearMap.integral_apply hint']
  rfl

end RLM

end

section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering ComplexConjugate

namespace RLM

lemma phi_shift (k : ℝ) (y x : R2) : Phi k y x = Phi k (y - x) 0 := by unfold Phi; simp

lemma phi_fshift (k : ℝ) (y x : R2) :
    fderiv ℝ (fun y => Phi k y x) y = fderiv ℝ (fun z => Phi k z 0) (y - x) := by
  have : (fun y => Phi k y x) = fun y => (fun z => Phi k z 0) (y - x) := funext fun y => phi_shift k y x
  rw [this]; exact fderiv_comp_sub (f := fun z => Phi k z 0) x

/-- decay of the vertical difference `Φ(·,x) - Φ(·,z)` and its gradient along `Γ_b` -/
lemma G_decay (k : ℝ) (hk : 0 < k) (b : ℝ) (x z : R2) (hx : b < x 1) (hz : z 1 < b) (h0 : z 0 = x 0) :
    ∃ CG : ℝ, 0 ≤ CG ∧ ∀ t : ℝ, ‖Phi k (pt t b) x - Phi k (pt t b) z‖ ≤ CG * LPG.wt (x 0) t ∧
      ‖fderiv ℝ (fun y => Phi k y x - Phi k y z) (pt t b)‖ ≤ CG * LPG.wt (x 0) t := by
  obtain ⟨R, C, hV⟩ := Phi_vertical_difference_decay k hk (max |b - x 1| |b - z 1|)
  set d := min (x 1 - b) (b - z 1)
  have d0 : 0 < d := lt_min (by linarith) (by linarith)
  obtain ⟨M, M0, hM⟩ := diff_bdd k hk d d0
  refine ⟨|C| + M * (1 + |R|) ^ (3/2:ℝ), by positivity, fun t => ?_⟩
  set y : R2 := pt t b
  have dx : d ≤ ‖y - x‖ := by
    have h1 := dist_line t b x; have h2 := neg_le_abs (b - x 1)
    have h3 := min_le_left (x 1 - b) (b - z 1); linarith
  have dz : d ≤ ‖y - z‖ := by
    have h1 := dist_line t b z; have h2 := le_abs_self (b - z 1)
    have h3 := min_le_right (x 1 - b) (b - z 1); linarith
  have nx : y ≠ x := fun e => by rw [e, sub_self, norm_zero] at dx; linarith
  have nz : y ≠ z := fun e => by rw [e, sub_self, norm_zero] at dz; linarith
  have hf : fderiv ℝ (fun y => Phi k y x - Phi k y z) y =
      fderiv ℝ (fun y => Phi k y x) y - fderiv ℝ (fun y => Phi k y z) y :=
    fderiv_sub (phi_fd k hk x y nx).differentiableAt (phi_fd k hk z y nz).differentiableAt
  have w0 : 0 ≤ LPG.wt (x 0) t := LPG.wt_nonneg _ _
  have P0 : 0 ≤ M * (1 + |R|) ^ (3/2:ℝ) * LPG.wt (x 0) t := by positivity
  have C0 : 0 ≤ |C| * LPG.wt (x 0) t := by positivity
  by_cases hR : R ≤ |t - x 0|
  · have e0 : (y - x) 0 = (y - z) 0 := by simp [y, pt, h0]
    have e1 : (y - x) 0 = t - x 0 := by simp [y, pt]
    have b1 : |(y - x) 1| ≤ max |b - x 1| |b - z 1| := by simp [y, pt]
    have b2 : |(y - z) 1| ≤ max |b - x 1| |b - z 1| := by simp [y, pt]
    obtain ⟨a1, a2, -⟩ := hV (y - x) (y - z) e0 (by rw [e1]; exact hR) b1 b2 0 (by simp)
    have ew : (1 + |(y - x) 0|) ^ (-(3/2:ℝ)) = LPG.wt (x 0) t := by
      rw [e1, LPG.wt, abs_sub_comm]
    rw [ew] at a1 a2
    rw [hf, phi_fshift k y x, phi_fshift k y z, phi_shift k y x, phi_shift k y z]
    constructor
    · refine a1.trans ?_; nlinarith [le_abs_self C]
    · refine a2.trans ?_; nlinarith [le_abs_self C]
  · push_neg at hR
    obtain ⟨m1, m2⟩ := hM y x z dx dz
    have L : 1 ≤ (1 + |R|) ^ (3/2:ℝ) * LPG.wt (x 0) t := by
      have hle : 1 + |x 0 - t| ≤ 1 + |R| := by
        rw [abs_sub_comm]; linarith [le_abs_self R]
      have := Real.rpow_le_rpow_of_nonpos (by positivity) hle (show -(3/2:ℝ) ≤ 0 by norm_num)
      have q : (1 + |R|) ^ (3/2:ℝ) * (1 + |R|) ^ (-(3/2:ℝ)) = 1 := by
        rw [← Real.rpow_add (by positivity)]; simp
      unfold LPG.wt
      calc (1:ℝ) = (1 + |R|) ^ (3/2:ℝ) * (1 + |R|) ^ (-(3/2:ℝ)) := q.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
    have : M ≤ M * (1 + |R|) ^ (3/2:ℝ) * LPG.wt (x 0) t := by nlinarith
    constructor <;> nlinarith

lemma gf_cont (b : ℝ) (U : Set R2) (hU : IsOpen U) (hline : ∀ t : ℝ, (pt t b : R2) ∈ U)
    (V W : R2 → ℂ) (hV : ContDiffOn ℝ 2 V U) (hW : ContDiffOn ℝ 2 W U) :
    Continuous fun t => GF V W (pt 0 1) (pt t b) := by
  have cV : Continuous fun t => V (pt t b) := hV.continuousOn.comp_continuous (pt_line_cont b) hline
  have cW : Continuous fun t => W (pt t b) := hW.continuousOn.comp_continuous (pt_line_cont b) hline
  have cdV : Continuous fun t => fderiv ℝ V (pt t b) (pt 0 1) :=
    ((hV.continuousOn_fderiv_of_isOpen hU (by norm_num)).comp_continuous (pt_line_cont b) hline).clm_apply
      continuous_const
  have cdW : Continuous fun t => fderiv ℝ W (pt t b) (pt 0 1) :=
    ((hW.continuousOn_fderiv_of_isOpen hU (by norm_num)).comp_continuous (pt_line_cont b) hline).clm_apply
      continuous_const
  exact (cV.mul cdW).sub (cW.mul cdV)

/-- **P4 for the full upward field** `Wf` (limit `A → ∞` of `vT_rep_line`). -/
theorem Wf_rep_line (k : ℝ) (hk : 0 < k) (h : ℝ) (φ : ℝ → ℂ) (hφ : AEStronglyMeasurable φ volume) (M : ℝ)
    (hM : ∀ t, ‖φ t‖ ≤ M) (b : ℝ) (hb : h + 2 ≤ b) (x z : R2) (hx : b < x 1) (hz : z 1 < b)
    (h0 : z 0 = x 0) :
    ∫ t, GF (Wf k h φ) (fun y => Phi k y x - Phi k y z) (pt 0 1) (pt t b) = Wf k h φ x := by
  set G : R2 → ℂ := fun y => Phi k y x - Phi k y z
  obtain ⟨CG, CG0, hG⟩ := G_decay k hk b x z hx hz h0
  obtain ⟨K, hK⟩ := vT_unif k hk h b φ hφ M hM
  have hl : ∀ t : ℝ, h + 1 ≤ (pt t b : R2) 1 ∧ (pt t b : R2) 1 ≤ b := fun t => by
    rw [pt1]; exact ⟨by linarith, le_rfl⟩
  have K0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (pt 0 b) (hl 0).1 (hl 0).2).1
  have ne : ‖(pt 0 1 : R2)‖ ≤ 1 := (norm_pt_le 0 1).trans (by simp)
  have o1 : ∀ c : ℝ, IsOpen {y : R2 | c < y 1} := fun c => isOpen_lt continuous_const (by fun_prop)
  have o2 : ∀ c : ℝ, IsOpen {y : R2 | y 1 < c} := fun c => isOpen_lt (by fun_prop) continuous_const
  set U : Set R2 := {y | h < y 1} ∩ ({y | z 1 < y 1} ∩ {y | y 1 < x 1})
  have hUo : IsOpen U := (o1 h).inter ((o1 _).inter (o2 _))
  have hline : ∀ t : ℝ, (pt t b : R2) ∈ U := fun t =>
    ⟨by simp only [mem_setOf_eq, pt1]; linarith, by simp only [mem_setOf_eq, pt1]; linarith,
      by simp only [mem_setOf_eq, pt1]; linarith⟩
  have Ux : ∀ y ∈ U, y ≠ x := fun y hy e => by rw [e] at hy; exact lt_irrefl (x 1) hy.2.2
  have Uz : ∀ y ∈ U, y ≠ z := fun y hy e => by rw [e] at hy; exact lt_irrefl (z 1) hy.2.1
  have hGc : ContDiffOn ℝ 2 G U := (phi_cd k hk x U Ux).sub (phi_cd k hk z U Uz)
  have lhs : Tendsto (fun A => ∫ t, GF (vT k h A φ) G (pt 0 1) (pt t b)) atTop
      (𝓝 (∫ t, GF (Wf k h φ) G (pt 0 1) (pt t b))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => 2 * (K * (CG * LPG.wt (x 0) t)))
      (Eventually.of_forall fun A => (gf_cont b U hUo hline _ G
        ((vT_cd k h A φ hφ M hM).mono fun y hy => hy.1) hGc).aestronglyMeasurable)
      (Eventually.of_forall fun A => Eventually.of_forall fun t => ?_)
      ((((LPG.integrable_wt (x 0)).const_mul CG).const_mul K).const_mul 2)
      (Eventually.of_forall fun t => ?_)
    · obtain ⟨v1, v2⟩ := hK A (pt t b) (hl t).1 (hl t).2
      obtain ⟨g1, g2⟩ := hG t
      have g2' : ‖fderiv ℝ G (pt t b) (pt 0 1)‖ ≤ CG * LPG.wt (x 0) t :=
        ((fderiv ℝ G (pt t b)).le_opNorm _).trans (by nlinarith [norm_nonneg (fderiv ℝ G (pt t b))])
      unfold GF
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      have := LPG.wt_nonneg (x 0) t
      nlinarith [mul_le_mul v1 g2' (norm_nonneg _) K0, mul_le_mul g1 v2 (norm_nonneg _) (by positivity)]
    · obtain ⟨t1, t2⟩ := vT_tend k hk h φ hφ M hM (pt t b) (hl t).1
      have e : GF (Wf k h φ) G (pt 0 1) (pt t b) =
          (∫ s, kap k (pt s h) (pt t b) * (2 * φ s)) * fderiv ℝ G (pt t b) (pt 0 1) -
            G (pt t b) * ∫ s, 2 * φ s * Dkap k (pt s h) (pt t b) (pt 0 1) := by
        unfold GF; rw [Wf_fd k hk h φ hφ M hM (pt t b) (by rw [pt1]; exact hb)]; rfl
      rw [e]
      exact (t1.mul_const _).sub ((t2 (pt 0 1)).const_mul _)
  have rhs := (vT_tend k hk h φ hφ M hM x (by linarith)).1
  refine tendsto_nhds_unique (lhs.congr' ?_) rhs
  filter_upwards [eventually_ge_atTop 0] with A hA
  exact vT_rep_line k hk h A b hA (by linarith) φ hφ M hM x z hx hz

lemma Wf_eq (k : ℝ) (hk : 0 < k) (h : ℝ) (ψ : ℝ → ℂ) (x : R2) (hx : x ∈ Uplus h) :
    2 * ∫ t, dPhi_dy2 k x (pt t h) * ψ t = Wf k h ψ x := by
  have hx1 : h < x 1 := hx
  unfold Wf
  rw [← integral_const_mul]
  congr 1; funext t
  rw [DPLF.dPhi_dy2_eq_up k hk x h t hx1]
  simp only [kap]
  rw [norm_sub_rev, nsq, pt1]
  ring

/-- **P4 (representation on a line) for a UPRC field**: if `w = 2∫ ∂Φ/∂y₂(·,(t,h)) φ(t) dt` above
`Γ_h` with `φ ∈ L^∞`, then for `b ≥ h + 2`, `x` above `Γ_b` and `z` vertically below it under `Γ_b`,
`∫_{Γ_b} (w ∂₂G - G ∂₂w) = w(x)` with `G = Φ(·,x) - Φ(·,z)`. -/
theorem w_rep_line (k : ℝ) (hk : 0 < k) (w : R2 → ℂ) (h : ℝ) (φ : ℝ → ℂ) (hφ : MemLp φ ⊤ volume)
    (hrep : ∀ x ∈ Uplus h, w x = 2 * ∫ t, dPhi_dy2 k x (pt t h) * φ t) (b : ℝ) (hb : h + 2 ≤ b)
    (x z : R2) (hx : b < x 1) (hz : z 1 < b) (h0 : z 0 = x 0) :
    ∫ t, GF w (fun y => Phi k y x - Phi k y z) (pt 0 1) (pt t b) = w x := by
  obtain ⟨M, M0, hae⟩ := RLU.memLp_top_ae_bound hφ
  set φ' : ℝ → ℂ := fun t => if ‖φ t‖ ≤ M then φ t else 0
  have hee : φ =ᵐ[volume] φ' := by
    filter_upwards [hae] with t ht; simp [φ', ht]
  have hM' : ∀ t, ‖φ' t‖ ≤ M := fun t => by
    by_cases ht : ‖φ t‖ ≤ M
    · simp [φ', ht]
    · simp [φ', ht, M0]
  have hφ' : AEStronglyMeasurable φ' volume := hφ.1.congr hee
  have hW : ∀ y ∈ Uplus h, w y = Wf k h φ' y := fun y hy => by
    rw [hrep y hy, ← Wf_eq k hk h φ' y hy]
    congr 1
    exact integral_congr_ae (hee.mono fun t ht => by simp only; rw [ht])
  have hopen : IsOpen (Uplus h) := isOpen_lt continuous_const (by fun_prop)
  have hloc : ∀ y ∈ Uplus h, w =ᶠ[𝓝 y] Wf k h φ' := fun y hy => by
    filter_upwards [hopen.mem_nhds hy] with y' hy' using hW y' hy'
  have hxU : x ∈ Uplus h := show h < x 1 by linarith
  rw [hW x hxU, ← Wf_rep_line k hk h φ' hφ' M hM' b hb x z hx hz h0]
  congr 1; funext t
  have ht : (pt t b : R2) ∈ Uplus h := show h < (pt t b : R2) 1 by rw [pt1]; linarith
  unfold GF
  rw [hW _ ht, (hloc _ ht).fderiv_eq]

end RLM

end


section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering ComplexConjugate

namespace RLM



section P7
variable (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k) (w : R2 → ℂ) (h : ℝ) (hh : fsup f < h)
  (Dw : R2 → (R2 →L[ℝ] ℂ)) (hc : ContDiffOn ℝ 2 w (Dplus f)) (hb : IsBC1On (stripPlus f h) w Dw)
  (hH : IsHelmholtzOn (Dplus f) k w) (hw : ∀ s, w (gpt f s) = 0)
include hf hk hh hc hb hH hw


/-- **Boundary representation** (P4 + P7, under the band hypothesis (B1)):
`w(x) = -∫ G(gpt s) (1 + f'(s)²) ∂₂w(gpt s) ds`, `G = Φ(·,x) - Φ(·,z)`, for `x` above `Γ_H`. -/
theorem w_bdry_rep (hu : ℝ) (φ : ℝ → ℂ) (hφ : MemLp φ ⊤ volume)
    (hrep : ∀ x ∈ Uplus hu, w x = 2 * ∫ t, dPhi_dy2 k x (pt t hu) * φ t)
    (H : ℝ) (hHf : fsup f < H) (hhH : h ≤ H) (huH : hu + 2 ≤ H)
    (hband : ∃ Cb : ℝ, ∀ y ∈ Dplus f, y 1 ≤ H → ‖w y‖ ≤ Cb ∧ ‖fderiv ℝ w y‖ ≤ Cb)
    (x z : R2) (hHx : H < x 1) (δ : ℝ) (hδ : 0 < δ) (hzf : ∀ s, z 1 + δ ≤ f s) (h0 : z 0 = x 0) :
    w x = -∫ s, (Phi k (gpt f s) x - Phi k (gpt f s) z) *
        (((1 + deriv f s ^ 2 : ℝ) : ℂ) * Dw (gpt f s) (pt 0 1)) := by
  have hzH : z 1 < H := by have := hzf 0; have := f_le_fsup f hf 0; linarith
  rw [← w_rep_line k hk w hu φ hφ hrep H huH x z hHx hzH h0]
  exact dir_rep f hf k hk w h hh Dw hc hb hH hw x z H hHf hhH hHx δ hδ hzf h0 hband

end P7

end RLM

end
























end RSSD

open RSSD in
theorem solution : type_of% @RSSD.RLM.w_bdry_rep := @RSSD.RLM.w_bdry_rep
