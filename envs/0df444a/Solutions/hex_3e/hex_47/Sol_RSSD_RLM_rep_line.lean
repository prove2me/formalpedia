-- Prove2me | solution 1 for RSSD.RLM.rep_line
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T13:15:18.145477+00:00
-- url     : https://prove2.me/submissions/b3e27d9f-c134-4ba0-b1f0-f4360cc42741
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
open RoughSurfaceScattering

namespace RLM



lemma sig_pt (t h : ℝ) : sig (pt t h) = pt t (-h) := by simp [sig, pt]




lemma sI_apply (x : R2) : sI x = sig x := rfl

lemma sig_sub (x y : R2) : sig x - sig y = sig (x - y) := by
  rw [← sI_apply, ← sI_apply, ← sI_apply, map_sub]

lemma fderiv_sig (f : R2 → ℂ) (x : R2) (hf : DifferentiableAt ℝ f (sig x)) :
    fderiv ℝ (fun x => f (sig x)) x = (fderiv ℝ f (sig x)).comp
      (sI.toContinuousLinearEquiv : R2 →L[ℝ] R2) := by
  have := hf.hasFDerivAt.comp x (sI.toContinuousLinearEquiv : R2 →L[ℝ] R2).hasFDerivAt
  exact this.fderiv

lemma pt10_eq : pt 1 0 = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  ext i; fin_cases i <;> simp [pt]

lemma pt01_eq : pt 0 1 = EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  ext i; fin_cases i <;> simp [pt]

lemma lap_eq (f : R2 → ℂ) (y : R2) :
    Laplacian.laplacian f y =
      fderiv ℝ (fderiv ℝ f) y (pt 1 0) (pt 1 0) + fderiv ℝ (fderiv ℝ f) y (pt 0 1) (pt 0 1) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 2) ℝ)]
  simp only [iteratedFDeriv_two_apply, Fin.sum_univ_two, EuclideanSpace.basisFun_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, pt10_eq, pt01_eq]

/-- divergence theorem on the upper half disc for divergence-free fields -/
theorem div_upper (H R : ℝ) (hR : 0 < R) (U : Set R2) (hU : IsOpen U)
    (hsub : {y : R2 | ‖y - pt 0 H‖ ≤ R ∧ H ≤ y 1} ⊆ U)
    (P Q : R2 → ℂ) (hP : ContDiffOn ℝ 1 P U) (hQ : ContDiffOn ℝ 1 Q U)
    (hdiv : ∀ y ∈ U, fderiv ℝ P y (pt 1 0) + fderiv ℝ Q y (pt 0 1) = 0) :
    (∫ t in (-R)..R, Q (pt t H)) =
      ∫ ψ in (0:ℝ)..Real.pi, (Real.cos ψ • P (pt (R * Real.cos ψ) (H + R * Real.sin ψ)) +
          Real.sin ψ • Q (pt (R * Real.cos ψ) (H + R * Real.sin ψ))) * R := by
  set L : R2 →L[ℝ] R2 := (sI.toContinuousLinearEquiv : R2 →L[ℝ] R2) with hL
  have hLx : ∀ x, L x = sig x := fun x => rfl
  have hLf : (⇑L) = sig := funext hLx
  have U'o : IsOpen (sig ⁻¹' U) := hU.preimage (hLf ▸ L.continuous)
  have hsub' : {y : R2 | ‖y - pt 0 (-H)‖ ≤ R ∧ y 1 ≤ -H} ⊆ sig ⁻¹' U := by
    intro y ⟨h1, h2⟩
    apply hsub
    refine ⟨?_, ?_⟩
    · have : sig y - pt 0 H = sig (y - pt 0 (-H)) := by
        rw [← sig_sub, sig_pt, neg_neg]
      rw [this, norm_sig]; exact h1
    · simp [sig, pt]; linarith
  have hmaps : Set.MapsTo sig (sig ⁻¹' U) U := fun y hy => hy
  have Lcd : ContDiff ℝ 1 (fun y => sig y) := hLf ▸ L.contDiff
  have hP' : ContDiffOn ℝ 1 (fun y => P (sig y)) (sig ⁻¹' U) := hP.comp Lcd.contDiffOn hmaps
  have hQ' : ContDiffOn ℝ 1 (fun y => -Q (sig y)) (sig ⁻¹' U) := (hQ.comp Lcd.contDiffOn hmaps).neg
  have key := RoughSurfaceScattering.divergence_halfdisc (-H) R hR (sig ⁻¹' U) U'o hsub'
    (fun y => P (sig y)) (fun y => -Q (sig y)) hP' hQ'
  have harea : (∫ y in {y : R2 | ‖y - pt 0 (-H)‖ < R ∧ y 1 < -H},
        (fderiv ℝ (fun y => P (sig y)) y (pt 1 0) + fderiv ℝ (fun y => -Q (sig y)) y (pt 0 1))) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro y ⟨h1, h2⟩
    have hy : y ∈ sig ⁻¹' U := hsub' ⟨h1.le, h2.le⟩
    have hn : U ∈ 𝓝 (sig y) := hU.mem_nhds hy
    have dP : DifferentiableAt ℝ P (sig y) :=
      (hP.differentiableOn (by norm_num) _ hy).differentiableAt hn
    have dQ : DifferentiableAt ℝ Q (sig y) :=
      (hQ.differentiableOn (by norm_num) _ hy).differentiableAt hn
    have e1 := fderiv_sig P y dP
    have e2 : fderiv ℝ (fun y => -Q (sig y)) y = -((fderiv ℝ Q (sig y)).comp L) := by
      exact (dQ.hasFDerivAt.comp y L.hasFDerivAt).neg.fderiv
    rw [e1, e2]
    have := hdiv (sig y) hy
    have s1 : L (pt 1 0) = pt 1 0 := by ext i; fin_cases i <;> simp [hLx, sig, pt]
    have s2 : L (pt 0 1) = -pt 0 1 := by ext i; fin_cases i <;> simp [hLx, sig, pt]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply]
    rw [← hL, s1, s2, map_neg, neg_neg]; exact this
  rw [harea] at key
  have hflat : (∫ t in (-R)..R, -Q (sig (pt t (-H)))) = -∫ t in (-R)..R, Q (pt t H) := by
    rw [intervalIntegral.integral_neg]; simp [sig_pt]
  rw [hflat] at key
  have harc : (∫ φ in (-Real.pi)..0,
        (Real.cos φ • P (sig (pt (R * Real.cos φ) (-H + R * Real.sin φ))) +
          Real.sin φ • -Q (sig (pt (R * Real.cos φ) (-H + R * Real.sin φ)))) * R) =
      ∫ ψ in (0:ℝ)..Real.pi, (Real.cos ψ • P (pt (R * Real.cos ψ) (H + R * Real.sin ψ)) +
          Real.sin ψ • Q (pt (R * Real.cos ψ) (H + R * Real.sin ψ))) * R := by
    rw [← neg_neg (0:ℝ), ← intervalIntegral.integral_comp_neg]
    simp only [neg_zero, neg_neg]
    apply intervalIntegral.integral_congr
    intro φ _
    simp only [Real.cos_neg, Real.sin_neg, sig_pt]
    congr 2
    · congr 2; ring_nf
    · rw [neg_smul, smul_neg]; congr 3; ring_nf
  rw [harc] at key
  linear_combination -key

end RLM

namespace RLM




lemma hasFDerivAt_d {U : Set R2} (hU : IsOpen U) {V : R2 → ℂ} (hV : ContDiffOn ℝ 2 V U)
    {y : R2} (hy : y ∈ U) (a : R2) :
    HasFDerivAt (fun y => fderiv ℝ V y a) ((fderiv ℝ (fderiv ℝ V) y).flip a) y := by
  have ddv : DifferentiableAt ℝ (fderiv ℝ V) y :=
    ((hV.fderiv_of_isOpen hU (m := 1) (by norm_num)).differentiableOn (by norm_num) y hy).differentiableAt
      (hU.mem_nhds hy)
  have := ddv.hasFDerivAt.clm_apply (hasFDerivAt_const a y)
  simpa using this


lemma d_contDiffOn {U : Set R2} (hU : IsOpen U) {V : R2 → ℂ} (hV : ContDiffOn ℝ 2 V U) (a : R2) :
    ContDiffOn ℝ 1 (fun y => fderiv ℝ V y a) U :=
  (hV.fderiv_of_isOpen hU (m := 1) (by norm_num)).clm_apply contDiffOn_const





lemma green_div {U : Set R2} (hU : IsOpen U) {k : ℝ} {V W : R2 → ℂ}
    (hV : ContDiffOn ℝ 2 V U) (hW : ContDiffOn ℝ 2 W U)
    (hVH : IsHelmholtzOn U k V) (hWH : IsHelmholtzOn U k W) (y : R2) (hy : y ∈ U) :
    fderiv ℝ (GF V W (pt 1 0)) y (pt 1 0) + fderiv ℝ (GF V W (pt 0 1)) y (pt 0 1) = 0 := by
  have hn := hU.mem_nhds hy
  have dV : DifferentiableAt ℝ V y := (hV.differentiableOn (by norm_num) y hy).differentiableAt hn
  have dW : DifferentiableAt ℝ W y := (hW.differentiableOn (by norm_num) y hy).differentiableAt hn
  have h1 := (dV.hasFDerivAt.mul (hasFDerivAt_d hU hW hy (pt 1 0))).sub
    (dW.hasFDerivAt.mul (hasFDerivAt_d hU hV hy (pt 1 0)))
  have h2 := (dV.hasFDerivAt.mul (hasFDerivAt_d hU hW hy (pt 0 1))).sub
    (dW.hasFDerivAt.mul (hasFDerivAt_d hU hV hy (pt 0 1)))
  rw [HasFDerivAt.fderiv (f := GF V W (pt 1 0)) h1, HasFDerivAt.fderiv (f := GF V W (pt 0 1)) h2]
  have hv := hVH y hy
  have hw := hWH y hy
  rw [lap_eq] at hv hw
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
  linear_combination (V y) * hw - (W y) * hv



lemma GF_cd {U : Set R2} (hU : IsOpen U) {V W : R2 → ℂ}
    (hV : ContDiffOn ℝ 2 V U) (hW : ContDiffOn ℝ 2 W U) (u : R2) : ContDiffOn ℝ 1 (GF V W u) U :=
  ((hV.of_le (by norm_num)).mul (d_contDiffOn hU hW _)).sub ((hW.of_le (by norm_num)).mul (d_contDiffOn hU hV _))

end RLM

end

section

open ComplexConjugate

namespace RLM





open MeasureTheory Filter Topology
open RoughSurfaceScattering







lemma arc1 (H R ψ : ℝ) : arc H R ψ 1 = H + R * Real.sin ψ := by simp [arc, pt]

lemma arc_norm (H R ψ : ℝ) (hR : 0 ≤ R) : ‖arc H R ψ - pt 0 H‖ = R := by
  have e : arc H R ψ - pt 0 H = R • pt (Real.cos ψ) (Real.sin ψ) := by
    ext i; fin_cases i <;> simp [arc, pt]
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg hR, EuclideanSpace.norm_eq]
  simp [pt, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]

lemma arc_up (H R ψ : ℝ) (hR : 0 ≤ R) (hψ : ψ ∈ Set.Icc 0 Real.pi) : H ≤ arc H R ψ 1 := by
  rw [arc1]; have := Real.sin_nonneg_of_nonneg_of_le_pi hψ.1 hψ.2; nlinarith




variable {k : ℝ} {H : ℝ} {U : Set R2} {v : R2 → ℂ} {C : ℝ}





end RLM

end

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









lemma coord1_le (z : R2) : |z 1| ≤ ‖z‖ := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  rw [Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (z 0)]



end RLM

end



section

open MeasureTheory
open RoughSurfaceScattering
open scoped ContDiff

attribute [local instance] instNACG_CLM2'

namespace LPG

attribute [local instance] instBS2



variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]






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








lemma int_decay (g : ℝ → ℂ) (hg : Continuous g) (c : ℝ)
    (hb : ∀ t, ‖g t‖ ≤ c * (1 + |t|) ^ (-(3/2:ℝ))) : Integrable g := by
  refine Integrable.mono' ((LPG.integrable_wt 0).const_mul c) hg.aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  have : LPG.wt 0 t = (1 + |t|) ^ (-(3/2:ℝ)) := by simp [LPG.wt, abs_neg]
  rw [this]; exact hb t




end RLM

end

section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering ComplexConjugate

namespace RLM


lemma pt_dec (x y : ℝ) : (pt x y : R2) = x • pt 1 0 + y • pt 0 1 := by
  ext i; fin_cases i <;> simp [pt]

lemma clm_pt (L : R2 →L[ℝ] ℂ) (x y : ℝ) :
    L (pt x y) = (x : ℂ) * L (pt 1 0) + (y : ℂ) * L (pt 0 1) := by
  rw [pt_dec, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]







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


lemma unit_cs (ψ : ℝ) : ‖(pt (Real.cos ψ) (Real.sin ψ) : R2)‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; simp [pt, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]

lemma arc_sub (H R ψ : ℝ) : arc H R ψ - pt 0 H = R • (pt (Real.cos ψ) (Real.sin ψ) : R2) := by
  ext i; fin_cases i <;> simp [arc, pt]

/-- Reciprocity: two radiating solutions have zero Green flux through `Γ_H`. -/
theorem recip (k H C : ℝ) (C0 : 0 ≤ C) (U : Set R2) (hU : IsOpen U) (hsub : {y : R2 | H ≤ y 1} ⊆ U)
    (V W : R2 → ℂ) (hV : ContDiffOn ℝ 2 V U) (hW : ContDiffOn ℝ 2 W U)
    (hVH : IsHelmholtzOn U k V) (hWH : IsHelmholtzOn U k W)
    (sV : SommUp k H C V) (sW : SommUp k H C W)
    (hI : Integrable fun t => GF V W (pt 0 1) (pt t H)) :
    ∫ t, GF V W (pt 0 1) (pt t H) = 0 := by
  have lim1 := intervalIntegral_tendsto_integral hI tendsto_neg_atTop_atBot tendsto_id
  -- arc identity for R ≥ 1
  have arcI : ∀ R : ℝ, 1 ≤ R → ‖∫ t in (-R)..R, GF V W (pt 0 1) (pt t H)‖ ≤
      2 * C ^ 2 * Real.pi / R := by
    intro R hR
    have hR0 : 0 < R := by linarith
    rw [div_upper H R hR0 U hU (fun y hy => hsub hy.2) _ _ (GF_cd hU hV hW _) (GF_cd hU hV hW _)
      (fun y hy => green_div hU hV hW hVH hWH y hy)]
    have bnd : ∀ ψ ∈ uIoc (0:ℝ) Real.pi, ‖(Real.cos ψ • GF V W (pt 1 0) (arc H R ψ) +
        Real.sin ψ • GF V W (pt 0 1) (arc H R ψ)) * R‖ ≤ 2 * C ^ 2 / R := by
      intro ψ hψ
      rw [uIoc_of_le Real.pi_pos.le] at hψ
      set y := arc H R ψ
      set u : R2 := pt (Real.cos ψ) (Real.sin ψ)
      have hy1 : H ≤ y 1 := arc_up H R ψ hR0.le ⟨hψ.1.le, hψ.2⟩
      have hyn : ‖y - pt 0 H‖ = R := arc_norm H R ψ hR0.le
      have hin : (inner ℝ (‖y - pt 0 H‖⁻¹ • (y - pt 0 H)) u : ℝ) = 1 := by
        rw [hyn, arc_sub, smul_smul, inv_mul_cancel₀ hR0.ne', one_smul, real_inner_self_eq_norm_sq,
          unit_cs, one_pow]
      obtain ⟨v1, v2⟩ := sV y hy1 (hyn ▸ hR)
      obtain ⟨w1, w2⟩ := sW y hy1 (hyn ▸ hR)
      have eV := v2 u (unit_cs ψ).le
      have eW := w2 u (unit_cs ψ).le
      rw [hin, hyn] at eV eW
      rw [hyn] at v1 w1
      have alg : (Real.cos ψ • GF V W (pt 1 0) y + Real.sin ψ • GF V W (pt 0 1) y) =
          V y * (fderiv ℝ W y u - Complex.I * k * ((1:ℝ):ℂ) * W y) -
          W y * (fderiv ℝ V y u - Complex.I * k * ((1:ℝ):ℂ) * V y) := by
        simp only [GF, u, clm_pt _ (Real.cos ψ) (Real.sin ψ), Complex.real_smul]; ring
      rw [alg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR0]
      have hp : R ^ (-(1/2:ℝ)) * R ^ (-(3/2:ℝ)) = R⁻¹ ^ 2 := by
        rw [← Real.rpow_add hR0, show (-(1/2:ℝ)) + -(3/2) = -2 by norm_num, Real.rpow_neg hR0.le,
          inv_pow, show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
      have a1 : ‖V y * (fderiv ℝ W y u - Complex.I * k * ((1:ℝ):ℂ) * W y)‖ ≤ C ^ 2 * R⁻¹ ^ 2 := by
        rw [norm_mul, ← hp]
        calc _ ≤ (C * R ^ (-(1/2:ℝ))) * (C * R ^ (-(3/2:ℝ))) :=
              mul_le_mul v1 eW (norm_nonneg _) (by positivity)
          _ = _ := by ring
      have a2 : ‖W y * (fderiv ℝ V y u - Complex.I * k * ((1:ℝ):ℂ) * V y)‖ ≤ C ^ 2 * R⁻¹ ^ 2 := by
        rw [norm_mul, ← hp]
        calc _ ≤ (C * R ^ (-(1/2:ℝ))) * (C * R ^ (-(3/2:ℝ))) :=
              mul_le_mul w1 eV (norm_nonneg _) (by positivity)
          _ = _ := by ring
      have := (norm_sub_le _ _).trans (add_le_add a1 a2)
      calc _ ≤ (C ^ 2 * R⁻¹ ^ 2 + C ^ 2 * R⁻¹ ^ 2) * R := mul_le_mul_of_nonneg_right this hR0.le
        _ = 2 * C ^ 2 / R := by field_simp; ring
    have := intervalIntegral.norm_integral_le_of_norm_le_const bnd
    rw [sub_zero, abs_of_pos Real.pi_pos] at this
    calc _ ≤ 2 * C ^ 2 / R * Real.pi := this
      _ = _ := by ring
  -- conclude
  have lim2 : Tendsto (fun R : ℝ => ∫ t in (-R)..R, GF V W (pt 0 1) (pt t H)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have t0 : Tendsto (fun R : ℝ => 2 * C ^ 2 * Real.pi / R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (eventually_ge_atTop 1 |>.mono fun R hR => arcI R hR) t0
  exact tendsto_nhds_unique lim1 lim2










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

set_option maxHeartbeats 2000000 in
/-- `Φ(·, z)` for a source below `Γ_H` satisfies the upward vector Sommerfeld condition. -/
theorem phi_somm (k : ℝ) (hk : 0 < k) (H : ℝ) (z : R2) (hz : z 1 < H) :
    ∃ C : ℝ, 0 ≤ C ∧ SommUp k H C (fun y => Phi k y z) := by
  obtain ⟨C1, hC1, hrad⟩ := radial k hk
  set c : R2 := pt 0 H
  set d := H - z 1 with hd
  have d0 : 0 < d := by simp only [d]; linarith
  set L := ‖c - z‖
  set F := 1 + L / d
  have F1 : 1 ≤ F := by
    have : 0 ≤ L / d := div_nonneg (norm_nonneg _) d0.le
    simp only [F]; linarith
  obtain ⟨B, hB0, hB⟩ := qp_bound k (min (d ^ 2) 1) (lt_min (by positivity) one_pos)
  set A1 := C1 * F ^ (3/2:ℝ) + C1 * F ^ (1/2:ℝ) + 2 * k * L * (C1 * F ^ (1/2:ℝ))
  set A2 := (B + 2 * B + k * B) * (1 + L) ^ (3/2:ℝ)
  have L0 : 0 ≤ L := norm_nonneg _
  have A10 : 0 ≤ A1 := by positivity
  have A20 : 0 ≤ A2 := by positivity
  refine ⟨A1 + A2, add_nonneg A10 A20, fun y hy hr => ?_⟩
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
    simp only [r, ρ, L]; rw [this]; exact norm_sub_le _ _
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
        rw [e2] at this; exact this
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

lemma somm_mono (k H C C' : ℝ) (hC : C ≤ C') (V : R2 → ℂ) (h : SommUp k H C V) : SommUp k H C' V :=
  fun x hx hr => by
    obtain ⟨a, b⟩ := h x hx hr
    have r0 : 0 < ‖x - pt 0 H‖ := by linarith
    exact ⟨a.trans (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg r0.le _)),
      fun e he => (b e he).trans (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg r0.le _))⟩

lemma somm_sub (k H C C' : ℝ) (V W : R2 → ℂ) (hV : SommUp k H C V) (hW : SommUp k H C' W)
    (dV : ∀ x : R2, H ≤ x 1 → DifferentiableAt ℝ V x) (dW : ∀ x : R2, H ≤ x 1 → DifferentiableAt ℝ W x) :
    SommUp k H (C + C') (fun y => V y - W y) := fun x hx hr => by
  obtain ⟨a, b⟩ := hV x hx hr
  obtain ⟨a', b'⟩ := hW x hx hr
  refine ⟨(norm_sub_le _ _).trans (by rw [add_mul]; exact add_le_add a a'), fun e he => ?_⟩
  have hf : fderiv ℝ (fun y => V y - W y) x = fderiv ℝ V x - fderiv ℝ W x :=
    fderiv_sub (dV x hx) (dW x hx)
  rw [hf, ContinuousLinearMap.sub_apply]
  have := norm_sub_le (fderiv ℝ V x e - Complex.I * k * ((inner ℝ (‖x - pt 0 H‖⁻¹ • (x - pt 0 H)) e : ℝ) : ℂ) * V x)
    (fderiv ℝ W x e - Complex.I * k * ((inner ℝ (‖x - pt 0 H‖⁻¹ • (x - pt 0 H)) e : ℝ) : ℂ) * W x)
  rw [add_mul]
  refine le_trans (le_of_eq ?_) (this.trans (add_le_add (b e he) (b' e he)))
  congr 1; ring

lemma helm_sub (U : Set R2) (hU : IsOpen U) (k : ℝ) (V W : R2 → ℂ) (hV : ContDiffOn ℝ 2 V U)
    (hW : ContDiffOn ℝ 2 W U) (hVH : IsHelmholtzOn U k V) (hWH : IsHelmholtzOn U k W) :
    IsHelmholtzOn U k (fun y => V y - W y) := fun y hy => by
  have e := (hV.contDiffAt (hU.mem_nhds hy)).laplacian_sub (hW.contDiffAt (hU.mem_nhds hy))
  have e' : Laplacian.laplacian (fun y => V y - W y) y = Laplacian.laplacian V y - Laplacian.laplacian W y := e
  rw [e']
  have := hVH y hy; have := hWH y hy
  linear_combination hVH y hy - hWH y hy

lemma inner_e2 (v : R2) : inner ℝ v (pt 0 1) = v 1 := by
  simp [pt, PiLp.inner_apply, Fin.sum_univ_two]

lemma dist_line (t b : ℝ) (w : R2) : |b - w 1| ≤ ‖(pt t b : R2) - w‖ := by
  have := coord1_le ((pt t b : R2) - w); simpa [pt] using this

lemma phi_cd (k : ℝ) (hk : 0 < k) (w : R2) (U : Set R2) (hU : ∀ y ∈ U, y ≠ w) :
    ContDiffOn ℝ 2 (fun y => Phi k y w) U :=
  (RLU.phi_contDiffOn2 k hk.le w).mono fun y hy => hU y hy

lemma phi_hm (k : ℝ) (hk : 0 < k) (w : R2) (U : Set R2) (hU : ∀ y ∈ U, y ≠ w) :
    IsHelmholtzOn U k (fun y => Phi k y w) := fun y hy => phi_helmholtz k hk.le w y (hU y hy)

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

lemma gf_int (b : ℝ) (U : Set R2) (hU : IsOpen U) (hline : ∀ t : ℝ, (pt t b : R2) ∈ U)
    (V W : R2 → ℂ) (hV : ContDiffOn ℝ 2 V U) (hW : ContDiffOn ℝ 2 W U) (CV : ℝ)
    (hdec : ∀ s : ℝ, ‖V (pt s b)‖ ≤ CV * (1 + |s|) ^ (-(3/2:ℝ)) ∧
      ‖fderiv ℝ V (pt s b) (pt 0 1)‖ ≤ CV * (1 + |s|) ^ (-(3/2:ℝ)))
    (M : ℝ) (hM0 : 0 ≤ M) (hWb : ∀ t : ℝ, ‖W (pt t b)‖ ≤ M ∧ ‖fderiv ℝ W (pt t b)‖ ≤ M) :
    Integrable fun t => GF V W (pt 0 1) (pt t b) := by
  have cV : Continuous fun t => V (pt t b) := hV.continuousOn.comp_continuous (pt_line_cont b) hline
  have cW : Continuous fun t => W (pt t b) := hW.continuousOn.comp_continuous (pt_line_cont b) hline
  have cdV : Continuous fun t => fderiv ℝ V (pt t b) (pt 0 1) :=
    ((hV.continuousOn_fderiv_of_isOpen hU (by norm_num)).comp_continuous (pt_line_cont b) hline).clm_apply
      continuous_const
  have cdW : Continuous fun t => fderiv ℝ W (pt t b) (pt 0 1) :=
    ((hW.continuousOn_fderiv_of_isOpen hU (by norm_num)).comp_continuous (pt_line_cont b) hline).clm_apply
      continuous_const
  have ne : ‖(pt 0 1 : R2)‖ ≤ 1 := (norm_pt_le 0 1).trans (by simp)
  refine int_decay _ ((cV.mul cdW).sub (cW.mul cdV)) (2 * M * CV) fun t => ?_
  obtain ⟨v1, v2⟩ := hdec t
  obtain ⟨w1, w2⟩ := hWb t
  have w2' : ‖fderiv ℝ W (pt t b) (pt 0 1)‖ ≤ M :=
    ((fderiv ℝ W (pt t b)).le_opNorm _).trans (by nlinarith [norm_nonneg (fderiv ℝ W (pt t b))])
  have wt : 0 ≤ (1 + |t|) ^ (-(3/2:ℝ)) := Real.rpow_nonneg (by positivity) _
  unfold GF
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  nlinarith [mul_le_mul v1 w2' (norm_nonneg _) (by nlinarith [norm_nonneg (V (pt t b))]),
    mul_le_mul w1 v2 (norm_nonneg _) hM0]

lemma fd_e2 (k : ℝ) (hk : 0 < k) (w : R2) (t b : ℝ) (hne : (pt t b : R2) ≠ w) :
    fderiv ℝ (fun y => Phi k y w) (pt t b) (pt 0 1) =
      ((b - w 1 : ℝ) : ℂ) * (2 * Qp1 k ((w 0 - t) ^ 2 + (w 1 - b) ^ 2)) := by
  rw [(phi_fd k hk w _ hne).fderiv, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    inner_e2, nsq, Complex.real_smul]
  simp [pt]

/-- **Representation on a line** (P4): an upward radiating field with the half-plane
representation on `Γ_b`, tested against `Φ(·,x) - Φ(·,z)` with `x` above and `z` below `Γ_b`. -/
theorem rep_line (k : ℝ) (hk : 0 < k) (h b C CV : ℝ) (hb : h < b) (C0 : 0 ≤ C) (V : R2 → ℂ)
    (hV : ContDiffOn ℝ 2 V {y : R2 | h < y 1}) (hVH : IsHelmholtzOn {y : R2 | h < y 1} k V)
    (sV : SommUp k b C V)
    (hrep : ∀ x : R2, b < x 1 → V x = 2 * ∫ s, dPhi_dy2 k x (pt s b) * V (pt s b))
    (hdec : ∀ s : ℝ, ‖V (pt s b)‖ ≤ CV * (1 + |s|) ^ (-(3/2:ℝ)) ∧
      ‖fderiv ℝ V (pt s b) (pt 0 1)‖ ≤ CV * (1 + |s|) ^ (-(3/2:ℝ)))
    (x z : R2) (hx : b < x 1) (hz : z 1 < b) :
    ∫ t, GF V (fun y => Phi k y x - Phi k y z) (pt 0 1) (pt t b) = V x := by
  set x' : R2 := RoughSurfaceScattering.refl b x
  have hx'1 : x' 1 = 2 * b - x 1 := by simp [x', RoughSurfaceScattering.refl, pt]
  have hx'0 : x' 0 = x 0 := by simp [x', RoughSurfaceScattering.refl, pt]
  set d := min (x 1 - b) (b - z 1)
  have d0 : 0 < d := lt_min (by linarith) (by linarith)
  have dx : ∀ t : ℝ, d ≤ ‖(pt t b : R2) - x‖ := fun t => by
    have h1 := dist_line t b x; have h2 := neg_le_abs (b - x 1)
    have h3 := min_le_left (x 1 - b) (b - z 1); linarith
  have dx' : ∀ t : ℝ, d ≤ ‖(pt t b : R2) - x'‖ := fun t => by
    have := dist_line t b x'; rw [hx'1] at this
    have e : |b - (2 * b - x 1)| = x 1 - b := by rw [abs_of_pos (by linarith)]; ring
    rw [e] at this; exact (min_le_left _ _).trans this
  have dz : ∀ t : ℝ, d ≤ ‖(pt t b : R2) - z‖ := fun t => by
    have h1 := dist_line t b z; have h2 := le_abs_self (b - z 1)
    have h3 := min_le_right (x 1 - b) (b - z 1); linarith
  have nz : ∀ (w : R2) (t : ℝ), d ≤ ‖(pt t b : R2) - w‖ → (pt t b : R2) ≠ w := fun w t hw e => by
    rw [e, sub_self, norm_zero] at hw; linarith
  -- the two pieces
  set W2 : R2 → ℂ := fun y => Phi k y x' - Phi k y z
  obtain ⟨M, hM0, hM⟩ := diff_bdd k hk d d0
  -- open band containing the line
  set m := max h (max (x' 1) (z 1))
  have mb : m < b := max_lt hb (max_lt (by rw [hx'1]; linarith) hz)
  set U : Set R2 := {y | m < y 1}
  have hUo : IsOpen U := isOpen_lt continuous_const (by fun_prop)
  have hUsub : {y : R2 | b ≤ y 1} ⊆ U := fun y hy => lt_of_lt_of_le mb hy
  have hline : ∀ t : ℝ, (pt t b : R2) ∈ U := fun t => by show m < (pt t b : R2) 1; rw [pt1]; exact mb
  have Ux' : ∀ y ∈ U, y ≠ x' := fun y hy e => by
    have : m < y 1 := hy; rw [e] at this; linarith [le_max_left (x' 1) (z 1), le_max_right h (max (x' 1) (z 1))]
  have Uz : ∀ y ∈ U, y ≠ z := fun y hy e => by
    have : m < y 1 := hy; rw [e] at this; linarith [le_max_right (x' 1) (z 1), le_max_right h (max (x' 1) (z 1))]
  have UV : U ⊆ {y : R2 | h < y 1} := fun y hy =>
    show h < y 1 from lt_of_le_of_lt (le_max_left h _) hy
  have hVU : ContDiffOn ℝ 2 V U := hV.mono UV
  have hW2 : ContDiffOn ℝ 2 W2 U := (phi_cd k hk x' U Ux').sub (phi_cd k hk z U Uz)
  -- W2 is radiating, integral vanishes
  obtain ⟨Ca, Ca0, sa⟩ := phi_somm k hk b x' (by rw [hx'1]; linarith)
  obtain ⟨Cb, Cb0, sb⟩ := phi_somm k hk b z hz
  have sW2 : SommUp k b (Ca + Cb) W2 := somm_sub k b Ca Cb _ _ sa sb
    (fun y hy => (phi_fd k hk x' y (Ux' y (hUsub hy))).differentiableAt)
    (fun y hy => (phi_fd k hk z y (Uz y (hUsub hy))).differentiableAt)
  have hW2b : ∀ t : ℝ, ‖W2 (pt t b)‖ ≤ M ∧ ‖fderiv ℝ W2 (pt t b)‖ ≤ M := fun t =>
    hM _ x' z (dx' t) (dz t)
  have I2 := gf_int b U hUo hline V W2 hVU hW2 CV hdec M hM0 hW2b
  have hR2 : ∫ t, GF V W2 (pt 0 1) (pt t b) = 0 :=
    recip k b (max C (Ca + Cb)) (le_max_of_le_left C0) U hUo hUsub V W2 hVU hW2 (fun y hy => hVH y (UV hy))
      (helm_sub U hUo k _ _ (phi_cd k hk x' U Ux') (phi_cd k hk z U Uz) (phi_hm k hk x' U Ux')
        (phi_hm k hk z U Uz))
      (somm_mono k b C _ (le_max_left _ _) V sV) (somm_mono k b _ _ (le_max_right _ _) W2 sW2) I2
  set W : R2 → ℂ := fun y => Phi k y x - Phi k y z
  have hq : ∀ t : ℝ, (x' 0 - t) ^ 2 + (x' 1 - b) ^ 2 = (x 0 - t) ^ 2 + (x 1 - b) ^ 2 := fun t => by
    rw [hx'0, hx'1]; ring
  have hpt : ∀ t : ℝ, GF V W (pt 0 1) (pt t b) =
      V (pt t b) * (2 * dPhi_dy2 k x (pt t b)) + GF V W2 (pt 0 1) (pt t b) := fun t => by
    have n1 := nz x t (dx t); have n2 := nz x' t (dx' t); have n3 := nz z t (dz t)
    have hn : ‖(pt t b : R2) - x‖ = ‖(pt t b : R2) - x'‖ := by
      have a := nsq t b x; have c := nsq t b x'; rw [hq] at c
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by rw [a, c])
    have hP : Phi k (pt t b) x = Phi k (pt t b) x' := by unfold Phi; rw [hn]
    have fW : fderiv ℝ W (pt t b) = fderiv ℝ (fun y => Phi k y x) (pt t b) -
        fderiv ℝ (fun y => Phi k y z) (pt t b) :=
      fderiv_sub (phi_fd k hk x _ n1).differentiableAt (phi_fd k hk z _ n3).differentiableAt
    have fW2 : fderiv ℝ W2 (pt t b) = fderiv ℝ (fun y => Phi k y x') (pt t b) -
        fderiv ℝ (fun y => Phi k y z) (pt t b) :=
      fderiv_sub (phi_fd k hk x' _ n2).differentiableAt (phi_fd k hk z _ n3).differentiableAt
    unfold GF
    rw [fW, fW2, ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply, fd_e2 k hk x t b n1,
      fd_e2 k hk x' t b n2, hq, DPLF.dPhi_dy2_eq_up k hk x b t hx, hx'1]
    simp only [W, W2, hP]
    push_cast; ring
  -- integrability of the full flux
  set U' : Set R2 := U ∩ {y | y 1 < x 1}
  have hU'o : IsOpen U' := hUo.inter (isOpen_lt (by fun_prop) continuous_const)
  have hline' : ∀ t : ℝ, (pt t b : R2) ∈ U' := fun t => ⟨hline t, by show (pt t b : R2) 1 < x 1; rw [pt1]; exact hx⟩
  have U'x : ∀ y ∈ U', y ≠ x := fun y hy e => by
    have : y 1 < x 1 := hy.2; rw [e] at this; exact lt_irrefl _ this
  have hW : ContDiffOn ℝ 2 W U' :=
    (phi_cd k hk x U' U'x).sub (phi_cd k hk z U' fun y hy => Uz y hy.1)
  have I0 := gf_int b U' hU'o hline' V W (hVU.mono inter_subset_left) hW CV hdec M hM0
    (fun t => hM _ x z (dx t) (dz t))
  have I1 : Integrable fun t => V (pt t b) * (2 * dPhi_dy2 k x (pt t b)) := by
    refine (I0.sub I2).congr (Eventually.of_forall fun t => ?_)
    simp only [Pi.sub_apply]; rw [hpt t]; ring
  rw [integral_congr_ae (Eventually.of_forall hpt), integral_add I1 I2, hR2, add_zero, hrep x hx,
    ← integral_const_mul]
  congr 1; funext t; ring

end RLM

end





























end RSSD

open RSSD in
theorem solution : type_of% @RSSD.RLM.rep_line := @RSSD.RLM.rep_line
