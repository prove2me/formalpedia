-- Prove2me | solution 1 for RSSD.RLN.V_somm
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T13:15:13.375952+00:00
-- url     : https://prove2.me/submissions/7f693bdb-d6d2-48c1-adc0-7d3504b4bd5b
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









lemma coord1_le (z : R2) : |z 1| ≤ ‖z‖ := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  rw [Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (z 0)]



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







end LPG

end

section

open MeasureTheory Filter Topology
open RoughSurfaceScattering

attribute [local instance] instNACG_CLM2R

attribute [local instance] instBS2R

namespace RLM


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


































end RLU

end




section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering ComplexConjugate

namespace RLM

lemma phi_shift (k : ℝ) (y x : R2) : Phi k y x = Phi k (y - x) 0 := by unfold Phi; simp







end RLM

end



section

open MeasureTheory Filter Topology Set ENNReal

namespace RLG


lemma kp_nonneg (u : ℝ) : 0 ≤ kp u := by unfold kp; positivity





















end RLG

end








section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering

namespace RLN


lemma pt1 (a b : ℝ) : (pt a b : R2) 1 = b := by simp [pt]
lemma pt0 (a b : ℝ) : (pt a b : R2) 0 = a := by simp [pt]

lemma pt_ne (a b : ℝ) (hb : b ≠ 0) : (pt a b : R2) ≠ 0 := fun h => hb (by
  have := congrArg (fun z : R2 => z 1) h; simpa [pt] using this)

lemma cont_pt2 : Continuous (fun q : ℝ × ℝ => (pt q.1 q.2 : R2)) := by
  have : (fun q : ℝ × ℝ => (pt q.1 q.2 : R2)) = fun q => q.1 • pt 1 0 + q.2 • pt 0 1 := by
    funext q; ext i; fin_cases i <;> simp [pt]
  rw [this]; fun_prop

lemma P0_cd (k : ℝ) (hk : 0 < k) : ContDiffOn ℝ 2 (P0 k) {z | z ≠ 0} :=
  RLU.phi_contDiffOn2 k hk.le 0

lemma isOpen_ne0 : IsOpen {z : R2 | z ≠ 0} := isOpen_ne

lemma P0_c0 (k : ℝ) (hk : 0 < k) : ContinuousOn (P0 k) {z | z ≠ 0} := (P0_cd k hk).continuousOn
lemma P0_c1 (k : ℝ) (hk : 0 < k) : ContinuousOn (fderiv ℝ (P0 k)) {z | z ≠ 0} :=
  (P0_cd k hk).continuousOn_fderiv_of_isOpen isOpen_ne0 (by norm_num)
lemma P0_c2 (k : ℝ) (hk : 0 < k) : ContinuousOn (fderiv ℝ (fderiv ℝ (P0 k))) {z | z ≠ 0} :=
  ((P0_cd k hk).fderiv_of_isOpen isOpen_ne0 (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen
    isOpen_ne0 (by norm_num)

/-- bound of a continuous-on-`{z ≠ 0}` function along the compact parameter set -/
lemma near_bd {E : Type*} [NormedAddCommGroup E] (F : R2 → E) (hF : ContinuousOn F {z | z ≠ 0})
    (R a b lo hi c0 : ℝ) (ha : hi < a) (hc : c0 < lo) (hlh : lo ≤ hi) :
    ∃ B, 0 ≤ B ∧ ∀ u v x1, |u| ≤ R → lo ≤ v → v ≤ hi → a ≤ x1 → x1 ≤ b →
      ‖F (pt u (x1 - v)) - F (pt u (x1 - (2 * c0 - v)))‖ ≤ B := by
  set S : Set (ℝ × ℝ × ℝ) := Icc (-R) R ×ˢ (Icc a b ×ˢ Icc lo hi)
  have hS : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  set g : ℝ × ℝ × ℝ → E := fun p => F (pt p.1 (p.2.1 - p.2.2)) - F (pt p.1 (p.2.1 - (2 * c0 - p.2.2)))
  have hg : ContinuousOn g S := by
    refine ContinuousOn.sub ?_ ?_
    · refine hF.comp (cont_pt2.comp (continuous_fst.prodMk
        (continuous_snd.fst.sub continuous_snd.snd))).continuousOn fun p hp => ?_
      simp only [S, mem_prod, mem_Icc] at hp
      exact pt_ne _ _ (by linarith)
    · refine hF.comp (cont_pt2.comp (continuous_fst.prodMk
        (continuous_snd.fst.sub (continuous_const.sub continuous_snd.snd)))).continuousOn fun p hp => ?_
      simp only [S, mem_prod, mem_Icc] at hp
      exact pt_ne _ _ (by linarith)
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn hg
  refine ⟨max B 0, le_max_right _ _, fun u v x1 hu hv1 hv2 hx1 hx2 => ?_⟩
  have := hB (u, x1, v) ⟨abs_le.1 hu |>.imp id id |> fun h => ⟨h.1, h.2⟩, ⟨hx1, hx2⟩, ⟨hv1, hv2⟩⟩
  exact this.trans (le_max_left _ _)

lemma kp_lower (R u : ℝ) (hR : 0 ≤ R) (hu : |u| ≤ R) : 1 ≤ (1 + R) ^ (3/2:ℝ) * RLG.kp u := by
  unfold RLG.kp
  have h1 : (1 + R) ^ (-(3/2:ℝ)) ≤ (1 + |u|) ^ (-(3/2:ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
  calc (1:ℝ) = (1 + R) ^ (3/2:ℝ) * (1 + R) ^ (-(3/2:ℝ)) := by
        rw [← Real.rpow_add (by positivity)]; norm_num
    _ ≤ _ := by gcongr

/-- uniform decay of the reflected kernel `Φ(x - y) - Φ(x - y*)` and its first two derivatives -/
lemma kdec (k : ℝ) (hk : 0 < k) (lo hi c0 a b : ℝ) (hc : c0 < lo) (hlh : lo ≤ hi) (ha : hi < a) :
    ∃ CK, 0 ≤ CK ∧ ∀ u v x1 : ℝ, lo ≤ v → v ≤ hi → a ≤ x1 → x1 ≤ b →
      ‖P0 k (pt u (x1 - v)) - P0 k (pt u (x1 - (2 * c0 - v)))‖ ≤ CK * RLG.kp u ∧
      ‖fderiv ℝ (P0 k) (pt u (x1 - v)) - fderiv ℝ (P0 k) (pt u (x1 - (2 * c0 - v)))‖ ≤ CK * RLG.kp u ∧
      ‖fderiv ℝ (fderiv ℝ (P0 k)) (pt u (x1 - v)) -
        fderiv ℝ (fderiv ℝ (P0 k)) (pt u (x1 - (2 * c0 - v)))‖ ≤ CK * RLG.kp u := by
  set M := |a| + |b| + |lo| + |hi| + 2 * |c0|
  obtain ⟨R, C, hdec⟩ := Phi_vertical_difference_decay k hk M
  set R' := max R 0
  obtain ⟨B0, hB0, h0⟩ := near_bd (P0 k) (P0_c0 k hk) R' a b lo hi c0 ha hc hlh
  obtain ⟨B1, hB1, h1⟩ := near_bd (E := R2 →L[ℝ] ℂ) _ (P0_c1 k hk) R' a b lo hi c0 ha hc hlh
  obtain ⟨B2, hB2, h2⟩ := near_bd (E := R2 →L[ℝ] R2 →L[ℝ] ℂ) _ (P0_c2 k hk) R' a b lo hi c0 ha hc hlh
  set B := (B0 + B1 + B2) * (1 + R') ^ (3/2:ℝ)
  have hR' : 0 ≤ R' := le_max_right _ _
  refine ⟨max C B + 0, by positivity, fun u v x1 hv1 hv2 hx1 hx2 => ?_⟩
  have hk0 : 0 ≤ RLG.kp u := RLG.kp_nonneg u
  by_cases hu : R ≤ |u|
  · have hw1 : |(pt u (x1 - v) : R2) 1| ≤ M := by
      rw [pt1]; simp only [M]
      have := abs_sub (x1) v
      calc |x1 - v| ≤ |x1| + |v| := abs_sub _ _
        _ ≤ _ := by
          have : |x1| ≤ |a| + |b| := by rw [abs_le]; constructor <;> cases abs_cases a <;> cases abs_cases b <;> linarith
          have : |v| ≤ |lo| + |hi| := by rw [abs_le]; constructor <;> cases abs_cases lo <;> cases abs_cases hi <;> linarith
          linarith [abs_nonneg c0]
    have hw2 : |(pt u (x1 - (2 * c0 - v)) : R2) 1| ≤ M := by
      rw [pt1]; simp only [M]
      have : |x1| ≤ |a| + |b| := by rw [abs_le]; constructor <;> cases abs_cases a <;> cases abs_cases b <;> linarith
      have : |v| ≤ |lo| + |hi| := by rw [abs_le]; constructor <;> cases abs_cases lo <;> cases abs_cases hi <;> linarith
      calc |x1 - (2 * c0 - v)| ≤ |x1| + 2 * |c0| + |v| := by
            rw [abs_le]; constructor <;> cases abs_cases x1 <;> cases abs_cases c0 <;> cases abs_cases v <;> linarith
        _ ≤ _ := by linarith
    obtain ⟨d0, d1, d2, -⟩ := hdec (pt u (x1 - v)) (pt u (x1 - (2 * c0 - v))) (by simp [pt0])
      (by rw [pt0]; exact hu) hw1 hw2 0 (by simp)
    rw [pt0] at d0 d1 d2
    have hC : C ≤ max C B + 0 := by simp
    have hm : C * (1 + |u|) ^ (-(3 / 2 : ℝ)) ≤ (max C B + 0) * RLG.kp u :=
      mul_le_mul hC (by unfold RLG.kp; exact le_rfl) (by positivity) (by positivity)
    exact ⟨d0.trans hm, d1.trans hm, d2.trans hm⟩
  · push Not at hu
    have hu' : |u| ≤ R' := le_trans hu.le (le_max_left _ _)
    have hl := kp_lower R' u hR' hu'
    have key : ∀ X : ℝ, 0 ≤ X → X ≤ B0 + B1 + B2 → X ≤ (max C B + 0) * RLG.kp u := fun X hX0 hX => by
      calc X ≤ (B0 + B1 + B2) * 1 := by linarith
        _ ≤ (B0 + B1 + B2) * ((1 + R') ^ (3/2:ℝ) * RLG.kp u) := by gcongr
        _ = B * RLG.kp u := by simp only [B]; ring
        _ ≤ _ := by gcongr; simp
    refine ⟨key _ (by positivity) ?_, key _ (by positivity) ?_, key _ (by positivity) ?_⟩
    · linarith [h0 u v x1 hu' hv1 hv2 hx1 hx2]
    · linarith [h1 u v x1 hu' hv1 hv2 hx1 hx2]
    · linarith [h2 u v x1 hu' hv1 hv2 hx1 hx2]

end RLN

end

section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering

attribute [local instance] instNACG_CLM2n

namespace RLN

attribute [local instance] instBS2n


lemma rf_eq (c0 : ℝ) (y : R2) : rf c0 y = pt (y 0) (2 * c0 - y 1) := by
  ext i; fin_cases i <;> simp [rf, pt]

lemma rf_cd (c0 : ℝ) : ContDiff ℝ 2 (rf c0) := by
  unfold rf
  have h0 : ContDiff ℝ 2 (fun y : R2 => y 0) := (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ 2 (fun y : R2 => y 1) := (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff
  exact (h0.smul contDiff_const).add ((contDiff_const.sub h1).smul contDiff_const)

lemma sub_pt (x : R2) (a b : ℝ) : x - pt a b = pt (x 0 - a) (x 1 - b) := by
  ext i; fin_cases i <;> simp [pt]


lemma PJ_cd (k : ℝ) (hk : 0 < k) (c0 : ℝ) (q : R2 × R2) (h1 : q.1 - q.2 ≠ 0)
    (h2 : q.1 - rf c0 q.2 ≠ 0) : ContDiffAt ℝ 2 (PJ k c0) q := by
  have a1 : ContDiffAt ℝ 2 (P0 k) (q.1 - q.2) := (P0_cd k hk).contDiffAt (isOpen_ne0.mem_nhds h1)
  have a2 : ContDiffAt ℝ 2 (P0 k) (q.1 - rf c0 q.2) := (P0_cd k hk).contDiffAt (isOpen_ne0.mem_nhds h2)
  have l1 : ContDiffAt ℝ 2 (fun q : R2 × R2 => q.1 - q.2) q := by fun_prop
  have l2 : ContDiffAt ℝ 2 (fun q : R2 × R2 => q.1 - rf c0 q.2) q :=
    contDiffAt_fst.sub ((rf_cd c0).contDiffAt.comp q contDiffAt_snd)
  exact (a1.comp q l1).sub (a2.comp q l2)

lemma P0_dat (k : ℝ) (hk : 0 < k) (z : R2) (hz : z ≠ 0) : DifferentiableAt ℝ (P0 k) z :=
  ((P0_cd k hk).contDiffAt (isOpen_ne0.mem_nhds hz)).differentiableAt (by norm_num)

lemma DP0_dat (k : ℝ) (hk : 0 < k) (z : R2) (hz : z ≠ 0) : DifferentiableAt ℝ (fderiv ℝ (P0 k)) z :=
  (((P0_cd k hk).fderiv_of_isOpen isOpen_ne0 (m := 1) (by norm_num)).contDiffAt
    (isOpen_ne0.mem_nhds hz)).differentiableAt (by norm_num)

lemma P1_eq (k : ℝ) (hk : 0 < k) (c0 : ℝ) (x y : R2) (h1 : x - y ≠ 0) (h2 : x - rf c0 y ≠ 0) :
    LPG.P1 (PJ k c0) (x, y) = fderiv ℝ (P0 k) (x - y) - fderiv ℝ (P0 k) (x - rf c0 y) := by
  show fderiv ℝ (fun x' => P0 k (x' - y) - P0 k (x' - rf c0 y)) x = _
  have d1 : DifferentiableAt ℝ (fun x' => P0 k (x' - y)) x :=
    (P0_dat k hk _ h1).comp x (differentiableAt_id.sub_const y)
  have d2 : DifferentiableAt ℝ (fun x' => P0 k (x' - rf c0 y)) x :=
    (P0_dat k hk _ h2).comp x (differentiableAt_id.sub_const _)
  rw [fderiv_fun_sub d1 d2, fderiv_comp_sub (f := P0 k), fderiv_comp_sub (f := P0 k)]

lemma P2_eq (k : ℝ) (hk : 0 < k) (c0 : ℝ) (x y : R2) (h1 : x - y ≠ 0) (h2 : x - rf c0 y ≠ 0) :
    LPG.P2 (PJ k c0) (x, y) =
      fderiv ℝ (fderiv ℝ (P0 k)) (x - y) - fderiv ℝ (fderiv ℝ (P0 k)) (x - rf c0 y) := by
  show fderiv ℝ (fun x' => LPG.P1 (PJ k c0) (x', y)) x = _
  have o1 : IsOpen {x' : R2 | x' - y ≠ 0} := isOpen_ne.preimage (continuous_id.sub continuous_const)
  have o2 : IsOpen {x' : R2 | x' - rf c0 y ≠ 0} := isOpen_ne.preimage (continuous_id.sub continuous_const)
  have hev : (fun x' => LPG.P1 (PJ k c0) (x', y)) =ᶠ[𝓝 x]
      fun x' => fderiv ℝ (P0 k) (x' - y) - fderiv ℝ (P0 k) (x' - rf c0 y) := by
    filter_upwards [o1.mem_nhds h1, o2.mem_nhds h2] with x' a b
    exact P1_eq k hk c0 x' y a b
  rw [hev.fderiv_eq]
  have d1 : DifferentiableAt ℝ (fun x' => fderiv ℝ (P0 k) (x' - y)) x :=
    (DP0_dat k hk _ h1).comp x (differentiableAt_id.sub_const y)
  have d2 : DifferentiableAt ℝ (fun x' => fderiv ℝ (P0 k) (x' - rf c0 y)) x :=
    (DP0_dat k hk _ h2).comp x (differentiableAt_id.sub_const _)
  rw [fderiv_fun_sub d1 d2, fderiv_comp_sub (f := fderiv ℝ (P0 k)),
    fderiv_comp_sub (f := fderiv ℝ (P0 k))]

lemma kp_shift (u u' r : ℝ) (hr : 0 ≤ r) (h : |u - u'| ≤ r) :
    RLG.kp u ≤ (1 + r) ^ (3/2:ℝ) * RLG.kp u' := by
  unfold RLG.kp
  have h1 : 1 + |u'| ≤ (1 + |u|) * (1 + r) := by
    have : |u'| ≤ |u| + r := by
      have := abs_sub_abs_le_abs_sub u' u; rw [abs_sub_comm] at this; linarith
    nlinarith [abs_nonneg u]
  have hp : 0 < 1 + |u| := by positivity
  calc (1 + |u|) ^ (-(3/2:ℝ)) = (1 + r) ^ (3/2:ℝ) * ((1 + |u|) * (1 + r)) ^ (-(3/2:ℝ)) := by
        rw [Real.mul_rpow hp.le (by positivity), ← mul_assoc, mul_comm ((1 + r) ^ _), mul_assoc,
          ← Real.rpow_add (by positivity)]
        norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num))
        (by positivity)

/-- `LPG.hyp_of` with a merely measurable bounded density -/
theorem hyp_of' (Φ : R2 × R2 → ℂ) (γ : ℝ → R2) (hγ : Continuous γ) (c : ℝ → ℂ)
    (hc : AEStronglyMeasurable c volume)
    (M : ℝ) (hM : ∀ t, ‖c t‖ ≤ M) (U : Set R2) (hU : IsOpen U)
    (hΦ : ∀ x ∈ U, ∀ t, ContDiffAt ℝ 2 Φ (x, γ t))
    (hdec : ∀ x0 ∈ U, ∃ r > 0, ∃ C : ℝ, ∀ x ∈ Metric.ball x0 r, ∀ t,
      ‖Φ (x, γ t)‖ ≤ C * LPG.wt (x0 0) t ∧ ‖LPG.P1 Φ (x, γ t)‖ ≤ C * LPG.wt (x0 0) t ∧
        ‖LPG.P2 Φ (x, γ t)‖ ≤ C * LPG.wt (x0 0) t) :
    GIL.Hyp (fun x t => Φ (x, γ t) * c t) U := by
  set K : R2 → ℝ → ℂ := fun x t => Φ (x, γ t) * c t with hK
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hsl : ∀ x ∈ U, ∀ t, ContDiffAt ℝ 2 (fun x => Φ (x, γ t)) x := fun x hx t =>
    (hΦ x hx t).comp x (f := fun x => (x, γ t)) (by fun_prop)
  have hK1 : ∀ x ∈ U, ∀ t, GIL.K1 K x t = c t • LPG.P1 Φ (x, γ t) := by
    intro x hx t
    exact fderiv_mul_const ((hsl x hx t).differentiableAt (by norm_num)) (c t)
  have hP1d : ∀ x ∈ U, ∀ t, DifferentiableAt ℝ (fun x' => LPG.P1 Φ (x', γ t)) x := by
    intro x hx t
    exact (((LPG.contDiffAt_P1 Φ _ (hΦ x hx t)).comp x (f := fun x' => (x', γ t)) (by fun_prop)).differentiableAt
      (by norm_num))
  have hK2 : ∀ x ∈ U, ∀ t, GIL.K2 K x t = c t • LPG.P2 Φ (x, γ t) := by
    intro x hx t
    have hev : (fun x' => GIL.K1 K x' t) =ᶠ[nhds x] fun x' => c t • LPG.P1 Φ (x', γ t) := by
      filter_upwards [hU.mem_nhds hx] with x' hx'
      exact hK1 x' hx' t
    unfold GIL.K2
    rw [hev.fderiv_eq]
    exact ((hP1d x hx t).hasFDerivAt.const_smul (c t)).fderiv
  refine ⟨hU, fun t x hx => (hsl x hx t).mul contDiffAt_const, ?_, ?_, ?_, ?_⟩
  · intro x hx
    refine AEStronglyMeasurable.mul (Continuous.aestronglyMeasurable ?_) hc
    refine continuous_iff_continuousAt.2 fun t => ?_
    exact ((hΦ x hx t).continuousAt).comp (f := fun s => (x, γ s)) (by fun_prop)
  · intro x hx
    have : (GIL.K1 K x) = fun t => c t • LPG.P1 Φ (x, γ t) := funext (hK1 x hx)
    rw [this]
    refine hc.smul (Continuous.aestronglyMeasurable ?_)
    refine continuous_iff_continuousAt.2 fun t => ?_
    exact ((LPG.contDiffAt_P1 Φ _ (hΦ x hx t)).continuousAt).comp
      (f := fun s => (x, γ s)) (by fun_prop)
  · intro x hx
    have : (GIL.K2 K x) = fun t => c t • LPG.P2 Φ (x, γ t) := funext (hK2 x hx)
    rw [this]
    refine hc.smul (Continuous.aestronglyMeasurable ?_)
    refine continuous_iff_continuousAt.2 fun t => ?_
    exact (LPG.contDiffAt_P2 Φ _ (hΦ x hx t)).comp (f := fun s => (x, γ s)) (by fun_prop)
  · intro x0 hx0
    obtain ⟨r, hr, C, hb⟩ := hdec x0 hx0
    obtain ⟨r2, hr2, hsub⟩ := Metric.isOpen_iff.1 hU x0 hx0
    refine ⟨min r r2, lt_min hr hr2, (Metric.ball_subset_ball (min_le_right _ _)).trans hsub,
      fun t => M * (C * LPG.wt (x0 0) t), (LPG.integrable_wt _).const_mul _ |>.const_mul _, ?_⟩
    intro x hx t
    have hxr : x ∈ Metric.ball x0 r := Metric.ball_subset_ball (min_le_left _ _) hx
    have hxU : x ∈ U := hsub (Metric.ball_subset_ball (min_le_right _ _) hx)
    obtain ⟨b0, b1, b2⟩ := hb x hxr t
    have c0 : 0 ≤ C * LPG.wt (x0 0) t := (norm_nonneg _).trans b0
    refine ⟨?_, ?_, ?_⟩
    · show ‖Φ (x, γ t) * c t‖ ≤ M * (C * LPG.wt (x0 0) t)
      rw [norm_mul, mul_comm M]
      exact mul_le_mul b0 (hM t) (norm_nonneg _) c0
    · show _ ≤ M * (C * LPG.wt (x0 0) t)
      rw [hK1 x hxU t]
      refine (LPG.norm_smul_clm1 _ _).trans ?_
      calc ‖c t‖ * ‖LPG.P1 Φ (x, γ t)‖ ≤ M * (C * LPG.wt (x0 0) t) :=
            mul_le_mul (hM t) b1 (norm_nonneg _) hM0
        _ = _ := by ring
    · show _ ≤ M * (C * LPG.wt (x0 0) t)
      rw [hK2 x hxU t]
      refine (LPG.norm_smul_clm2 _ _).trans ?_
      calc ‖c t‖ * ‖LPG.P2 Φ (x, γ t)‖ ≤ M * (C * LPG.wt (x0 0) t) :=
            mul_le_mul (hM t) b2 (norm_nonneg _) hM0
        _ = _ := by ring


lemma gpt_cont (f : ℝ → ℝ) (hf : Continuous f) : Continuous (gpt f) :=
  cont_pt2.comp (continuous_id.prodMk hf)

lemma rf_gpt (c0 : ℝ) (f : ℝ → ℝ) (s : ℝ) : rf c0 (gpt f s) = pt s (2 * c0 - f s) := by
  rw [rf_eq]; simp [gpt, pt]

lemma cc1 : Continuous (fun x : R2 => x 1) := (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).continuous

lemma ne1 (f : ℝ → ℝ) (hi a : ℝ) (hhi : ∀ s, f s ≤ hi) (ha : hi < a) (x : R2) (hx : a < x 1) (s : ℝ) :
    x - gpt f s ≠ 0 := by
  rw [gpt, sub_pt]; exact pt_ne _ _ (by linarith [hhi s])

lemma ne2 (f : ℝ → ℝ) (lo hi c0 a : ℝ) (hlo : ∀ s, lo ≤ f s) (hc0 : c0 < lo) (hlh : lo ≤ hi) (ha : hi < a)
    (x : R2) (hx : a < x 1) (s : ℝ) : x - rf c0 (gpt f s) ≠ 0 := by
  rw [rf_gpt, sub_pt]; exact pt_ne _ _ (by linarith [hlo s])

lemma abs_c_le (x x0 : R2) (r : ℝ) (hx : x ∈ Metric.ball x0 r) :
    |x 0 - x0 0| ≤ r ∧ |x 1 - x0 1| ≤ r := by
  have hd : ‖x - x0‖ < r := by rw [← dist_eq_norm]; exact hx
  have h0 := RLM.coord0_le (x - x0)
  have h1 := RLM.coord1_le (x - x0)
  simp only [PiLp.sub_apply] at h0 h1
  exact ⟨by linarith, by linarith⟩

theorem V_hyp (k : ℝ) (hk : 0 < k) (f : ℝ → ℝ) (hf : Continuous f) (lo hi c0 a b : ℝ)
    (hlo : ∀ s, lo ≤ f s) (hhi : ∀ s, f s ≤ hi) (hc0 : c0 < lo) (ha : hi < a)
    (c : ℝ → ℂ) (hc : AEStronglyMeasurable c volume) (Mc : ℝ) (hMc : ∀ s, ‖c s‖ ≤ Mc) :
    GIL.Hyp (fun x t => PJ k c0 (x, gpt f t) * c t) {x : R2 | a < x 1 ∧ x 1 < b} := by
  have hlh : lo ≤ hi := (hlo 0).trans (hhi 0)
  have hU : IsOpen {x : R2 | a < x 1 ∧ x 1 < b} :=
    (isOpen_lt continuous_const cc1).inter (isOpen_lt cc1 continuous_const)
  refine hyp_of' (PJ k c0) (gpt f) (gpt_cont f hf) c hc Mc hMc _ hU
    (fun x hx t => PJ_cd k hk c0 _ (ne1 f hi a hhi ha x hx.1 t) (ne2 f lo hi c0 a hlo hc0 hlh ha x hx.1 t))
    ?_
  intro x0 hx0
  obtain ⟨h1, h2⟩ := hx0
  set r := min (x0 1 - a) (b - x0 1) / 2 with hrdef
  have hr : 0 < r := by rw [hrdef]; exact half_pos (lt_min (by linarith) (by linarith))
  have hr1 : r ≤ (x0 1 - a) / 2 := by rw [hrdef]; gcongr; exact min_le_left _ _
  obtain ⟨CK, hCK, hK⟩ := kdec k hk lo hi c0 (x0 1 - r) (x0 1 + r) hc0 hlh (by linarith)
  refine ⟨r, hr, CK * (1 + r) ^ (3/2:ℝ), fun x hx t => ?_⟩
  obtain ⟨d0, d1⟩ := abs_c_le x x0 r hx
  have hxa : a < x 1 := by have := (abs_le.1 d1).1; linarith
  obtain ⟨k0, k1, k2⟩ := hK (x 0 - t) (f t) (x 1) (hlo t) (hhi t)
    (by linarith [(abs_le.1 d1).1]) (by linarith [(abs_le.1 d1).2])
  have e1 : x - gpt f t = pt (x 0 - t) (x 1 - f t) := by rw [gpt, sub_pt]
  have e2 : x - rf c0 (gpt f t) = pt (x 0 - t) (x 1 - (2 * c0 - f t)) := by rw [rf_gpt, sub_pt]
  have hs : CK * RLG.kp (x 0 - t) ≤ CK * (1 + r) ^ (3/2:ℝ) * LPG.wt (x0 0) t := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (kp_shift _ _ r hr.le ?_) hCK
    rw [show x 0 - t - (x0 0 - t) = x 0 - x0 0 by ring]; exact d0
  have n1 := ne1 f hi a hhi ha x hxa t
  have n2 := ne2 f lo hi c0 a hlo hc0 hlh ha x hxa t
  refine ⟨?_, ?_, ?_⟩
  · show ‖P0 k (x - gpt f t) - P0 k (x - rf c0 (gpt f t))‖ ≤ _
    rw [e1, e2]; exact k0.trans hs
  · rw [P1_eq k hk c0 x _ n1 n2, e1, e2]; exact k1.trans hs
  · rw [P2_eq k hk c0 x _ n1 n2, e1, e2]; exact k2.trans hs

section VF
variable (k : ℝ) (hk : 0 < k) (f : ℝ → ℝ) (hf : Continuous f) (lo hi c0 a b : ℝ)
  (hlo : ∀ s, lo ≤ f s) (hhi : ∀ s, f s ≤ hi) (hc0 : c0 < lo) (ha : hi < a)
  (c : ℝ → ℂ) (hc : AEStronglyMeasurable c volume) (Mc : ℝ) (hMc : ∀ s, ‖c s‖ ≤ Mc)


lemma P0_phi (y x : R2) : P0 k (x - y) = Phi k x y := by
  rw [RLM.phi_shift k x y]; rfl


include hk hf hlo hhi hc0 ha hc hMc in
theorem V_fd (x : R2) (hx : a < x 1 ∧ x 1 < b) (u : R2) :
    fderiv ℝ (V k c0 f c) x u = ∫ t, c t * (fderiv ℝ (P0 k) (x - gpt f t) u -
      fderiv ℝ (P0 k) (x - rf c0 (gpt f t)) u) := by
  have hlh : lo ≤ hi := (hlo 0).trans (hhi 0)
  have hH := V_hyp k hk f hf lo hi c0 a b hlo hhi hc0 ha c hc Mc hMc
  have hfd := (GIL.hasFDerivAt_int hH x hx).fderiv
  have hv : V k c0 f c = fun x => ∫ t, PJ k c0 (x, gpt f t) * c t := rfl
  rw [hv, hfd, ContinuousLinearMap.integral_apply (GIL.integrable_K1 hH x hx)]
  congr 1; funext t
  have n1 := ne1 f hi a hhi ha x hx.1 t
  have n2 := ne2 f lo hi c0 a hlo hc0 hlh ha x hx.1 t
  have hcd : ContDiffAt ℝ 2 (fun x => PJ k c0 (x, gpt f t)) x :=
    (PJ_cd k hk c0 _ n1 n2).comp x (f := fun x => (x, gpt f t)) (by fun_prop)
  have : GIL.K1 (fun x t => PJ k c0 (x, gpt f t) * c t) x t = c t • LPG.P1 (PJ k c0) (x, gpt f t) :=
    fderiv_mul_const (hcd.differentiableAt (by norm_num)) (c t)
  rw [this, P1_eq k hk c0 x _ n1 n2]; rfl

end VF

end RLN

end

section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering ComplexConjugate

namespace RLM

set_option maxHeartbeats 4000000 in
theorem phi_somm_u (k : ℝ) (hk : 0 < k) (H δ Lm : ℝ) (hδ : 0 < δ) (hLm : 0 ≤ Lm) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : R2, z 1 + δ ≤ H → ‖pt 0 H - z‖ ≤ Lm →
      SommUp k H C (fun y => Phi k y z) := by
  obtain ⟨C1, hC1, hrad⟩ := radial k hk
  set c : R2 := pt 0 H
  set d := δ with hd
  have d0 : 0 < d := hδ
  set L := Lm
  set F := 1 + L / d
  have F1 : 1 ≤ F := by
    have : 0 ≤ L / d := div_nonneg hLm d0.le
    simp only [F]; linarith
  obtain ⟨B, hB0, hB⟩ := qp_bound k (min (d ^ 2) 1) (lt_min (by positivity) one_pos)
  set A1 := C1 * F ^ (3/2:ℝ) + C1 * F ^ (1/2:ℝ) + 2 * k * L * (C1 * F ^ (1/2:ℝ))
  set A2 := (B + 2 * B + k * B) * (1 + L) ^ (3/2:ℝ)
  have L0 : 0 ≤ L := hLm
  have A10 : 0 ≤ A1 := by positivity
  have A20 : 0 ≤ A2 := by positivity
  refine ⟨A1 + A2, add_nonneg A10 A20, fun z hz hLz y hy hr => ?_⟩
  set r := ‖y - c‖
  set ρ := ‖y - z‖
  have r0 : 0 < r := by linarith
  have hρd : d ≤ ρ := by
    have := coord1_le (y - z); simp only [PiLp.sub_apply] at this
    simp only [d, ρ]; linarith [le_abs_self (y 1 - z 1)]
  have ρ0 : 0 < ρ := by linarith
  have hyz : y ≠ z := fun e => by
    have : ρ = 0 := by simp [ρ, e]
    linarith
  have rle : r ≤ ρ + L := by
    have : y - c = (y - z) - (c - z) := by abel
    have h2 : r ≤ ρ + ‖c - z‖ := by simp only [r, ρ]; rw [this]; exact norm_sub_le _ _
    linarith
  have hfd := (phi_fd k hk z y hyz).fderiv
  have hFe : ∀ e : R2, fderiv ℝ (fun y => Phi k y z) y e =
      (inner ℝ (y - z) e : ℂ) * (2 * Qp1 k (ρ ^ 2)) := fun e => by
    rw [hfd]; simp [ρ, inner_sub_left]
  have hval : Phi k y z = Qp k (ρ ^ 2) := phi_eq_Qp k hk y z hyz
  by_cases hρ1 : 1 ≤ ρ
  · obtain ⟨q1, q2⟩ := hrad ρ hρ1
    have hrF : r / F ≤ ρ := by
      rw [div_le_iff₀ (by linarith)]; simp only [F]
      have : L ≤ ρ * L / d := by rw [le_div_iff₀ d0]; nlinarith
      have e2 : ρ * (1 + L / d) = ρ + ρ * L / d := by ring
      linarith
    have s1 := rpow_shift ρ r F (1/2) F1 r0 hrF (by norm_num)
    have s3 := rpow_shift ρ r F (3/2) F1 r0 hrF (by norm_num)
    have rr : r⁻¹ * r ^ (-(1/2:ℝ)) = r ^ (-(3/2:ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add r0]; norm_num
    refine ⟨?_, fun e he => ?_⟩
    · beta_reduce; rw [hval]
      calc ‖Qp k (ρ ^ 2)‖ ≤ C1 * ρ ^ (-(1/2:ℝ)) := q1
        _ ≤ C1 * (F ^ (1/2:ℝ) * r ^ (-(1/2:ℝ))) := mul_le_mul_of_nonneg_left s1 hC1
        _ ≤ (A1 + A2) * r ^ (-(1/2:ℝ)) := by
            rw [← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            simp only [A1]; nlinarith [mul_nonneg hC1 (Real.rpow_nonneg (by linarith : (0:ℝ) ≤ F) (3/2:ℝ)),
              mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hk.le) L0)
                (mul_nonneg hC1 (Real.rpow_nonneg (by linarith : (0:ℝ) ≤ F) (1/2:ℝ)))]
    · beta_reduce; rw [hFe, hval]
      set uz : R2 := ρ⁻¹ • (y - z)
      set uc : R2 := r⁻¹ • (y - c)
      have i1 : (inner ℝ (y - z) e : ℝ) = ρ * inner ℝ uz e := by
        simp only [uz, real_inner_smul_left]; field_simp
      have alg : ((inner ℝ (y - z) e : ℝ) : ℂ) * (2 * Qp1 k (ρ ^ 2)) -
          Complex.I * k * ((inner ℝ uc e : ℝ) : ℂ) * Qp k (ρ ^ 2) =
          ((inner ℝ uz e : ℝ) : ℂ) * (2 * (ρ : ℂ) * Qp1 k (ρ ^ 2) - Complex.I * k * Qp k (ρ ^ 2)) +
          Complex.I * k * ((inner ℝ (uz - uc) e : ℝ) : ℂ) * Qp k (ρ ^ 2) := by
        rw [i1, inner_sub_left]; push_cast; ring
      have nuz : ‖uz‖ ≤ 1 := by
        simp only [uz, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ρ0]
        rw [inv_mul_cancel₀ ρ0.ne']
      have hud : ‖uz - uc‖ ≤ 2 * L / r := by
        have := unit_diff (y - z) (y - c) (sub_ne_zero.2 hyz) (by
          intro e0
          have : r = 0 := by simp [r, e0]
          linarith)
        have e2 : (y - z) - (y - c) = c - z := by abel
        rw [e2] at this
        exact this.trans (by gcongr)
      have b1 : |inner ℝ uz e| ≤ 1 := (abs_real_inner_le_norm _ _).trans
        (by nlinarith [norm_nonneg uz, norm_nonneg e])
      have b2 : |inner ℝ (uz - uc) e| ≤ 2 * L / r := (abs_real_inner_le_norm _ _).trans
        (by nlinarith [norm_nonneg (uz - uc), norm_nonneg e, show 0 ≤ 2 * L / r by positivity])
      rw [show (Complex.I * k * ((inner ℝ (‖y - pt 0 H‖⁻¹ • (y - pt 0 H)) e : ℝ) : ℂ)) =
        Complex.I * k * ((inner ℝ uc e : ℝ) : ℂ) from rfl]
      rw [alg]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hk, one_mul]
      have t1 : |inner ℝ uz e| * ‖2 * (ρ : ℂ) * Qp1 k (ρ ^ 2) - Complex.I * k * Qp k (ρ ^ 2)‖ ≤
          C1 * F ^ (3/2:ℝ) * r ^ (-(3/2:ℝ)) := by
        calc _ ≤ 1 * (C1 * ρ ^ (-(3/2:ℝ))) := mul_le_mul b1 q2 (norm_nonneg _) zero_le_one
          _ ≤ C1 * (F ^ (3/2:ℝ) * r ^ (-(3/2:ℝ))) := by rw [one_mul]; exact mul_le_mul_of_nonneg_left s3 hC1
          _ = _ := by ring
      have t2 : k * |inner ℝ (uz - uc) e| * ‖Qp k (ρ ^ 2)‖ ≤
          2 * k * L * (C1 * F ^ (1/2:ℝ)) * r ^ (-(3/2:ℝ)) := by
        calc _ ≤ k * (2 * L / r) * (C1 * (F ^ (1/2:ℝ) * r ^ (-(1/2:ℝ)))) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left b2 hk.le) (q1.trans
                (mul_le_mul_of_nonneg_left s1 hC1)) (norm_nonneg _) (by positivity)
          _ = 2 * k * L * (C1 * F ^ (1/2:ℝ)) * (r⁻¹ * r ^ (-(1/2:ℝ))) := by rw [div_eq_mul_inv]; ring
          _ = _ := by rw [rr]
      have := add_le_add t1 t2
      refine this.trans ?_
      have : C1 * F ^ (3/2:ℝ) + 2 * k * L * (C1 * F ^ (1/2:ℝ)) ≤ A1 + A2 := by
        simp only [A1]; nlinarith [mul_nonneg hC1 (Real.rpow_nonneg (by linarith : (0:ℝ) ≤ F) (1/2:ℝ))]
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg r0.le _)
  · push_neg at hρ1
    have hρs : ρ ^ 2 ∈ Icc (min (d ^ 2) 1) 1 :=
      ⟨(min_le_left _ _).trans (pow_le_pow_left₀ d0.le hρd 2), by nlinarith⟩
    obtain ⟨b0, b1⟩ := hB _ hρs
    have rL : r ≤ 1 + L := by linarith
    have p1 : (1 + L) ^ (-(1/2:ℝ)) ≤ r ^ (-(1/2:ℝ)) := Real.rpow_le_rpow_of_nonpos r0 rL (by norm_num)
    have p3 : (1 + L) ^ (-(3/2:ℝ)) ≤ r ^ (-(3/2:ℝ)) := Real.rpow_le_rpow_of_nonpos r0 rL (by norm_num)
    have L1 : 0 < 1 + L := by linarith
    have q : (1 + L) ^ (3/2:ℝ) * (1 + L) ^ (-(3/2:ℝ)) = 1 := by
      rw [← Real.rpow_add L1]; simp
    have q' : 1 ≤ (1 + L) ^ (3/2:ℝ) * (1 + L) ^ (-(1/2:ℝ)) := by
      rw [← Real.rpow_add L1]; exact Real.one_le_rpow (by linarith) (by norm_num)
    have base : ∀ X : ℝ, 0 ≤ X → X ≤ B + 2 * B + k * B → X ≤ (A1 + A2) * r ^ (-(3/2:ℝ)) := by
      intro X hX hXB
      calc X ≤ (B + 2 * B + k * B) * ((1 + L) ^ (3/2:ℝ) * (1 + L) ^ (-(3/2:ℝ))) := by rw [q, mul_one]; exact hXB
        _ ≤ A2 * r ^ (-(3/2:ℝ)) := by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left p3 A20
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    refine ⟨?_, fun e he => ?_⟩
    · beta_reduce; rw [hval]
      calc ‖Qp k (ρ ^ 2)‖ ≤ (B + 2 * B + k * B) * ((1 + L) ^ (3/2:ℝ) * (1 + L) ^ (-(1/2:ℝ))) := by
            nlinarith [mul_nonneg hk.le hB0]
        _ ≤ A2 * r ^ (-(1/2:ℝ)) := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left p1 A20
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · beta_reduce; rw [hFe, hval]
      refine base _ (norm_nonneg _) ?_
      refine (norm_sub_le _ _).trans ?_
      have ie : |inner ℝ (y - z) e| ≤ 1 := (abs_real_inner_le_norm _ _).trans
        (by nlinarith [norm_nonneg e])
      have iu : |inner ℝ (‖y - pt 0 H‖⁻¹ • (y - pt 0 H)) e| ≤ 1 := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (by
          show ‖y - pt 0 H‖ ≠ 0; linarith)]
        linarith
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hk, one_mul, Complex.norm_two]
      nlinarith [mul_le_mul ie b1 (norm_nonneg _) zero_le_one, mul_le_mul iu b0 (norm_nonneg _) zero_le_one,
        abs_nonneg (inner ℝ (y - z) e), norm_nonneg (Qp k (ρ ^ 2)), mul_nonneg hk.le hB0,
        mul_le_mul_of_nonneg_left (mul_le_mul iu b0 (norm_nonneg _) zero_le_one) hk.le]


end RLM

namespace RLN

attribute [local instance] instNACG_CLM2n3

lemma fd_P0_phi (k : ℝ) (x y : R2) :
    fderiv ℝ (P0 k) (x - y) = fderiv ℝ (fun x' => Phi k x' y) x := by
  have : (fun x' => Phi k x' y) = fun x' => P0 k (x' - y) := funext fun x' => (P0_phi k y x').symm
  rw [this, fderiv_comp_sub (f := P0 k)]


lemma pt_sub2 (a b c d : ℝ) : (pt a b : R2) - pt c d = pt (a - c) (b - d) := by
  ext i; fin_cases i <;> simp [pt]

lemma K1_eq (k : ℝ) (hk : 0 < k) (f : ℝ → ℝ) (lo hi c0 a : ℝ)
    (hlo : ∀ s, lo ≤ f s) (hhi : ∀ s, f s ≤ hi) (hc0 : c0 < lo) (ha : hi < a)
    (c : ℝ → ℂ) (x : R2) (hx : a < x 1) (t : ℝ) :
    GIL.K1 (fun x t => PJ k c0 (x, gpt f t) * c t) x t =
      c t • (fderiv ℝ (P0 k) (x - gpt f t) - fderiv ℝ (P0 k) (x - rf c0 (gpt f t))) := by
  have hlh : lo ≤ hi := (hlo 0).trans (hhi 0)
  have n1 := ne1 f hi a hhi ha x hx t
  have n2 := ne2 f lo hi c0 a hlo hc0 hlh ha x hx t
  have hcd : ContDiffAt ℝ 2 (fun x => PJ k c0 (x, gpt f t)) x :=
    (PJ_cd k hk c0 _ n1 n2).comp x (f := fun x => (x, gpt f t)) (by fun_prop)
  have : GIL.K1 (fun x t => PJ k c0 (x, gpt f t) * c t) x t = c t • LPG.P1 (PJ k c0) (x, gpt f t) :=
    fderiv_mul_const (hcd.differentiableAt (by norm_num)) (c t)
  rw [this, P1_eq k hk c0 x _ n1 n2]

/-- the truncated field satisfies the upward vector Sommerfeld condition -/
theorem V_somm (k : ℝ) (hk : 0 < k) (f : ℝ → ℝ) (hf : Continuous f) (lo hi c0 H : ℝ)
    (hlo : ∀ s, lo ≤ f s) (hhi : ∀ s, f s ≤ hi) (hc0 : c0 < lo) (ha : hi < H)
    (A : ℝ) (hA : 0 ≤ A) (φ : ℝ → ℂ) (hφ : AEStronglyMeasurable φ volume) (M : ℝ)
    (hM : ∀ s, ‖φ s‖ ≤ M) :
    ∃ C, 0 ≤ C ∧ RLM.SommUp k H C (V k c0 f ((Icc (-A) A).indicator φ)) := by
  have hlh : lo ≤ hi := (hlo 0).trans (hhi 0)
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set c := (Icc (-A) A).indicator φ with hcdef
  have hc : AEStronglyMeasurable c volume := hφ.indicator measurableSet_Icc
  have hMc : ∀ s, ‖c s‖ ≤ M := fun s => by
    by_cases hs : s ∈ Icc (-A) A
    · rw [hcdef, indicator_of_mem hs]; exact hM s
    · rw [hcdef, indicator_of_notMem hs, norm_zero]; exact M0
  have hcs : ∀ s, ‖c s‖ ≤ M * (Icc (-A) A).indicator (fun _ => (1:ℝ)) s := fun s => by
    by_cases hs : s ∈ Icc (-A) A
    · rw [hcdef, indicator_of_mem hs, indicator_of_mem hs, mul_one]; exact hM s
    · rw [hcdef, indicator_of_notMem hs, indicator_of_notMem hs, norm_zero, mul_zero]
  set Lm := A + |H| + |lo| + |hi| + 2 * |c0|
  have hLm : 0 ≤ Lm := by positivity
  obtain ⟨C1, hC1, hS⟩ := RLM.phi_somm_u k hk H (H - hi) Lm (by linarith) hLm
  have habs : ∀ s, |f s| ≤ |lo| + |hi| := fun s => by
    rw [abs_le]; constructor <;> cases abs_cases lo <;> cases abs_cases hi <;> linarith [hlo s, hhi s]
  have S1 : ∀ s ∈ Icc (-A) A, RLM.SommUp k H C1 (fun y => Phi k y (gpt f s)) := fun s hs =>
    hS _ (by simp [gpt, pt]; linarith [hhi s]) (by
      rw [gpt, pt_sub2]; refine (RLM.norm_pt_le _ _).trans ?_
      have : |0 - s| ≤ A := by rw [zero_sub, abs_neg, abs_le]; exact ⟨hs.1, hs.2⟩
      have : |H - f s| ≤ |H| + |f s| := abs_sub _ _
      linarith [habs s, abs_nonneg c0])
  have S2 : ∀ s ∈ Icc (-A) A, RLM.SommUp k H C1 (fun y => Phi k y (rf c0 (gpt f s))) := fun s hs =>
    hS _ (by rw [rf_gpt]; simp [pt]; linarith [hlo s, hhi s]) (by
      rw [rf_gpt, pt_sub2]; refine (RLM.norm_pt_le _ _).trans ?_
      have : |0 - s| ≤ A := by rw [zero_sub, abs_neg, abs_le]; exact ⟨hs.1, hs.2⟩
      have : |H - (2 * c0 - f s)| ≤ |H| + 2 * |c0| + |f s| := by
        rw [abs_le]; constructor <;> cases abs_cases H <;> cases abs_cases c0 <;> cases abs_cases (f s) <;> linarith
      linarith [habs s])
  refine ⟨2 * C1 * M * (2 * A), by positivity, fun x hx hr => ?_⟩
  set ρ := ‖x - pt 0 H‖
  have hxb : (hi + H) / 2 < x 1 ∧ x 1 < x 1 + 1 := ⟨by linarith, by linarith⟩
  have hH := V_hyp k hk f hf lo hi c0 ((hi + H) / 2) (x 1 + 1) hlo hhi hc0 (by linarith) c hc M hMc
  have hPJ : ∀ s, PJ k c0 (x, gpt f s) = Phi k x (gpt f s) - Phi k x (rf c0 (gpt f s)) := fun s => by
    simp only [PJ]; rw [P0_phi, P0_phi]
  refine ⟨?_, fun e he => ?_⟩
  · refine (RLM.int_bound A hA _ (2 * C1 * ρ ^ (-(1/2:ℝ)) * M) fun s => ?_).trans (le_of_eq (by ring))
    by_cases hs : s ∈ Icc (-A) A
    · rw [norm_mul, hPJ, mul_assoc]
      refine mul_le_mul ((norm_sub_le _ _).trans ?_) (hcs s) (norm_nonneg _) (by positivity)
      have := (S1 s hs x hx hr).1; have := (S2 s hs x hx hr).1
      simp only at *; linarith
    · rw [hcdef, indicator_of_notMem hs, mul_zero, norm_zero, indicator_of_notMem hs, mul_zero]
  · set u : ℂ := Complex.I * k * ((inner ℝ (ρ⁻¹ • (x - pt 0 H)) e : ℝ) : ℂ)
    have i1 : Integrable fun s => c s * (fderiv ℝ (P0 k) (x - gpt f s) e -
        fderiv ℝ (P0 k) (x - rf c0 (gpt f s)) e) := by
      have := (ContinuousLinearMap.apply ℝ ℂ e).integrable_comp (GIL.integrable_K1 hH x hxb)
      refine this.congr (Eventually.of_forall fun s => ?_)
      simp only [ContinuousLinearMap.apply_apply]
      rw [K1_eq k hk f lo hi c0 ((hi + H) / 2) hlo hhi hc0 (by linarith) c x hxb.1 s]
      simp [smul_eq_mul]
    have i0 : Integrable fun s => PJ k c0 (x, gpt f s) * c s := GIL.integrable_K hH x hxb
    rw [V_fd k hk f hf lo hi c0 ((hi + H) / 2) (x 1 + 1) hlo hhi hc0 (by linarith) c hc M hMc x hxb e]
    show ‖(∫ s, c s * (fderiv ℝ (P0 k) (x - gpt f s) e - fderiv ℝ (P0 k) (x - rf c0 (gpt f s)) e)) -
      u * ∫ s, PJ k c0 (x, gpt f s) * c s‖ ≤ _
    rw [← integral_const_mul, ← integral_sub i1 (i0.const_mul u)]
    refine (RLM.int_bound A hA _ (2 * C1 * ρ ^ (-(3/2:ℝ)) * M) fun s => ?_).trans (le_of_eq (by ring))
    by_cases hs : s ∈ Icc (-A) A
    · have q1 := (S1 s hs x hx hr).2 e he
      have q2 := (S2 s hs x hx hr).2 e he
      have alg : c s * (fderiv ℝ (P0 k) (x - gpt f s) e - fderiv ℝ (P0 k) (x - rf c0 (gpt f s)) e) -
          u * (PJ k c0 (x, gpt f s) * c s) =
          c s * ((fderiv ℝ (fun y => Phi k y (gpt f s)) x e - u * Phi k x (gpt f s)) -
            (fderiv ℝ (fun y => Phi k y (rf c0 (gpt f s))) x e - u * Phi k x (rf c0 (gpt f s)))) := by
        rw [hPJ, fd_P0_phi, fd_P0_phi]; ring
      have q1' : ‖fderiv ℝ (fun y => Phi k y (gpt f s)) x e - u * Phi k x (gpt f s)‖ ≤
          C1 * ρ ^ (-(3/2:ℝ)) := q1
      have q2' : ‖fderiv ℝ (fun y => Phi k y (rf c0 (gpt f s))) x e - u * Phi k x (rf c0 (gpt f s))‖ ≤
          C1 * ρ ^ (-(3/2:ℝ)) := q2
      rw [alg, norm_mul]
      calc _ ≤ (M * (Icc (-A) A).indicator (fun _ => (1:ℝ)) s) * (2 * C1 * ρ ^ (-(3/2:ℝ))) :=
            mul_le_mul (hcs s) ((norm_sub_le _ _).trans (by linarith)) (norm_nonneg _)
              (mul_nonneg M0 (indicator_nonneg (fun _ _ => zero_le_one) _))
        _ = _ := by ring
    · simp [hcdef, indicator_of_notMem hs]




end RLN

end













end RSSD

open RSSD in
theorem solution : type_of% @RSSD.RLN.V_somm := @RSSD.RLN.V_somm
