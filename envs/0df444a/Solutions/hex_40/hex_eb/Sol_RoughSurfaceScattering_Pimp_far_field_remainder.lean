-- Prove2me | solution 1 for RoughSurfaceScattering.Pimp_far_field_remainder
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T05:16:17.762099+00:00
-- url     : https://prove2.me/submissions/38d73bd3-9239-4ea0-97a8-e9eb4b27176c

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_c1.hex_c5.Thm_RoughSurfaceScattering_Pimp_far_field_profile

open MeasureTheory Filter Topology
open RoughSurfaceScattering

namespace PFR

lemma nb (A : R2 → ℂ) (z u : R2) (hA : ContDiffAt ℝ 4 A z) (hu : ‖u‖ ≤ 1) (C : ℝ)
    (h1 : ‖iteratedFDeriv ℝ 1 A z‖ ≤ C) (h2 : ‖iteratedFDeriv ℝ 2 A z‖ ≤ C)
    (h3 : ‖iteratedFDeriv ℝ 3 A z‖ ≤ C) :
    ‖fderiv ℝ A z‖ ≤ C ∧ ‖fderiv ℝ (fderiv ℝ A) z‖ ≤ C ∧
      ‖fderiv ℝ (fun z' => fderiv ℝ A z' u) z‖ ≤ C ∧
      ‖fderiv ℝ (fun z'' => fderiv ℝ (fun z' => fderiv ℝ A z' u) z'') z‖ ≤ C := by
  have e1 : ‖fderiv ℝ A z‖ = ‖iteratedFDeriv ℝ 1 A z‖ := by
    rw [← norm_iteratedFDeriv_fderiv (n := 0), norm_iteratedFDeriv_zero]
  have e2 : ‖fderiv ℝ (fderiv ℝ A) z‖ = ‖iteratedFDeriv ℝ 2 A z‖ := by
    rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ) (x := z) (f := fderiv ℝ (fderiv ℝ A)), norm_iteratedFDeriv_fderiv,
      norm_iteratedFDeriv_fderiv]
  have hC : 0 ≤ C := (norm_nonneg _).trans h1
  have v3 : ∀ y, ContDiffAt ℝ 4 A y → ∀ b,
      fderiv ℝ (fun z' => fderiv ℝ A z' u) y b = fderiv ℝ (fderiv ℝ A) y b u := by
    intro y hy b
    have hd : DifferentiableAt ℝ (fderiv ℝ A) y :=
      (hy.fderiv_right (m := 3) (by norm_num)).differentiableAt (by norm_num)
    rw [fderiv_clm_apply hd (differentiableAt_const u)]; simp
  have n2 : ‖fderiv ℝ (fderiv ℝ A) z‖ ≤ C := e2 ▸ h2
  refine ⟨e1 ▸ h1, n2, ?_, ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ hC fun b => ?_
    rw [v3 z hA b]
    calc ‖fderiv ℝ (fderiv ℝ A) z b u‖ ≤ ‖fderiv ℝ (fderiv ℝ A) z b‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (C * ‖b‖) * 1 := by
          gcongr
          exact ((fderiv ℝ (fderiv ℝ A) z).le_opNorm b).trans (by gcongr)
      _ = C * ‖b‖ := by ring
  · set g := fun z'' => fderiv ℝ (fun z' => fderiv ℝ A z' u) z'' with hg
    have hgd : DifferentiableAt ℝ g z :=
      (((hA.fderiv_right (m := 3) (by norm_num)).clm_apply
        (contDiffAt_const (c := u))).fderiv_right (m := 2) (by norm_num)).differentiableAt
        (by norm_num)
    have hD2 : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 A) z :=
      (hA.iteratedFDeriv_right (m := 1) (i := 2) (by norm_num)).differentiableAt (by norm_num)
    refine ContinuousLinearMap.opNorm_le_bound _ hC fun a => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b => ?_
    have hev : (fun y => g y b) =ᶠ[𝓝 z] fun y => iteratedFDeriv ℝ 2 A y ![b, u] := by
      filter_upwards [hA.eventually (by simp)] with y hy
      simp only [hg, v3 y hy b, iteratedFDeriv_two_apply]; rfl
    have hval : fderiv ℝ g z a b = iteratedFDeriv ℝ 3 A z (Fin.cons a ![b, u]) := by
      have h1' : fderiv ℝ (fun y => g y b) z a = fderiv ℝ g z a b := by
        rw [fderiv_clm_apply hgd (differentiableAt_const b)]; simp
      rw [← h1', hev.fderiv_eq, fderiv_continuousMultilinear_apply_const_apply hD2,
        iteratedFDeriv_succ_apply_left]
      simp
    rw [hval]
    calc _ ≤ ‖iteratedFDeriv ℝ 3 A z‖ * ∏ i, ‖(Fin.cons a ![b, u] : Fin 3 → R2) i‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ 3 A z‖ * (‖a‖ * (‖b‖ * ‖u‖)) := by
          simp [Fin.prod_univ_three, mul_assoc]
      _ ≤ C * (‖a‖ * (‖b‖ * 1)) := by gcongr
      _ = C * ‖a‖ * ‖b‖ := by ring

noncomputable def χb : ContDiffBump (0 : ℝ) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩

noncomputable def mm (t : ℝ) : ℝ := t * χb t

lemma mm_cd : ContDiff ℝ 4 mm := contDiff_id.mul χb.contDiff

lemma mm_le (t : ℝ) : |mm t| ≤ 3 / 4 := by
  unfold mm
  by_cases ht : |t| < 3 / 4
  · rw [abs_mul, abs_of_nonneg (χb.nonneg)]
    calc |t| * χb t ≤ |t| * 1 := by gcongr; exact χb.le_one
      _ ≤ 3 / 4 := by linarith
  · rw [χb.zero_of_le_dist (by
      show (3 / 4 : ℝ) ≤ dist t 0
      rw [Real.dist_eq, sub_zero]; linarith)]
    norm_num

lemma mm_eq {t : ℝ} (ht : |t| ≤ 1 / 2) : mm t = t := by
  unfold mm
  rw [χb.one_of_mem_closedBall (by
    show t ∈ Metric.closedBall (0 : ℝ) (1 / 2)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact ht), mul_one]

lemma mm_pos (t : ℝ) : 0 < 1 + mm t := by
  have := mm_le t; have := neg_abs_le (mm t); linarith

/-- Rescaled profile: `p = (ε, σ, a)`, `y` the displacement. -/
noncomputable def Ξ (k : ℝ) (V : ℝ × ℝ → ℂ) (q : (ℝ × ℝ × ℝ) × R2) : ℂ :=
  Complex.exp (Complex.I * k * (q.1.2.1 * q.2 0)) *
    (((1 + mm (q.1.1 * q.1.2.1 * q.2 0)) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
    V (q.1.1 / (1 + mm (q.1.1 * q.1.2.1 * q.2 0)), q.1.2.2 + q.2 1)

lemma Ξ_cd (k : ℝ) {V : ℝ × ℝ → ℂ} (hV : ContDiff ℝ 4 V) : ContDiff ℝ 4 (Ξ k V) := by
  have c0 : ContDiff ℝ 4 (fun q : (ℝ × ℝ × ℝ) × R2 => q.2 0) :=
    by fun_prop
  have c1 : ContDiff ℝ 4 (fun q : (ℝ × ℝ × ℝ) × R2 => q.2 1) :=
    by fun_prop
  have cε : ContDiff ℝ 4 (fun q : (ℝ × ℝ × ℝ) × R2 => q.1.1) := contDiff_fst.fst
  have cσ : ContDiff ℝ 4 (fun q : (ℝ × ℝ × ℝ) × R2 => q.1.2.1) := contDiff_fst.snd.fst
  have ca : ContDiff ℝ 4 (fun q : (ℝ × ℝ × ℝ) × R2 => q.1.2.2) := contDiff_fst.snd.snd
  have cm : ContDiff ℝ 4 (fun q : (ℝ × ℝ × ℝ) × R2 => 1 + mm (q.1.1 * q.1.2.1 * q.2 0)) :=
    contDiff_const.add (mm_cd.comp ((cε.mul cσ).mul c0))
  have hne : ∀ q : (ℝ × ℝ × ℝ) × R2, 1 + mm (q.1.1 * q.1.2.1 * q.2 0) ≠ 0 :=
    fun q => (mm_pos _).ne'
  unfold Ξ
  refine ContDiff.mul (ContDiff.mul ?_ ?_) ?_
  · exact Complex.contDiff_exp.comp (contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp cσ).mul (Complex.ofRealCLM.contDiff.comp c0)))
  · exact Complex.ofRealCLM.contDiff.comp (cm.rpow_const_of_ne hne)
  · exact hV.comp ((cε.div cm hne).prodMk (ca.add c1))

lemma coord_le' (z : R2) (i : Fin 2) : |z i| ≤ ‖z‖ := by
  have := PiLp.norm_apply_le z i
  simpa [Real.norm_eq_abs] using this

noncomputable def Af (k : ℝ) (z : R2) : ℂ := Pimp k 1 z + (1 + Complex.I) / (2 * Real.sqrt (Real.pi * k)) *
  Complex.exp (Complex.I * k * ‖z‖) * ((‖z‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)

section
variable {k δ M : ℝ} {V : ℝ × ℝ → ℂ}
  (hA : ∀ z : R2, δ⁻¹ < |z 0| → -1 < z 1 → z 1 < M + 1 →
    Af k z = Complex.exp (Complex.I * k * |z 0|) * ((|z 0| ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
      V (|z 0|⁻¹, z 1))
include hA

lemma loc_id {z y : R2} (hz : 2 * δ⁻¹ < |z 0|) (hz2 : 2 ≤ |z 0|) (h1 : 0 < z 1) (h2 : z 1 ≤ M)
    (hy : ‖y‖ < 1) :
    Af k (z + y) = (Complex.exp (Complex.I * k * |z 0|) * ((|z 0| ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ)) *
      Ξ k V ((|z 0|⁻¹, z 0 / |z 0|, z 1), y) := by
  have hy0 := (coord_le' y 0).trans_lt hy
  have hy1 := (coord_le' y 1).trans_lt hy
  have hzp : 0 < |z 0| := by linarith
  set σ := z 0 / |z 0| with hσ
  have hσ2 : σ * σ = 1 := by
    rw [hσ, div_mul_div_comm, ← sq, ← sq, sq_abs, div_self (pow_ne_zero 2 (abs_pos.mp hzp))]
  have hzσ : z 0 = σ * |z 0| := by rw [hσ, div_mul_cancel₀ _ hzp.ne']
  set t := |z 0|⁻¹ * σ * y 0 with ht
  have hσa : |σ| = 1 := by rw [hσ, abs_div, abs_abs, div_self hzp.ne']
  have hta : |t| ≤ 1 / 2 := by
    rw [ht, abs_mul, abs_mul, hσa, abs_inv, abs_abs, mul_one, inv_mul_le_iff₀ hzp]
    have := abs_nonneg (y 0); nlinarith
  have hmt : mm t = t := mm_eq hta
  have ht1 : 1 / 2 ≤ 1 + t := by have := neg_abs_le t; linarith
  have hzt : |z 0| * (1 + t) = |z 0| + σ * y 0 := by
    rw [ht]; field_simp
  have hw0 : (z + y) 0 = σ * (|z 0| * (1 + t)) := by
    rw [hzt, PiLp.add_apply, mul_add, ← mul_assoc, hσ2, one_mul, ← hzσ]
  have hwa : |(z + y) 0| = |z 0| * (1 + t) := by
    rw [hw0, abs_mul, hσa, one_mul, abs_of_pos (by nlinarith)]
  have hw1 : (z + y) 1 = z 1 + y 1 := by simp
  have hd : δ⁻¹ < |(z + y) 0| := by rw [hwa]; nlinarith
  have hA' := hA (z + y) hd (by rw [hw1]; have := neg_abs_le (y 1); linarith)
    (by rw [hw1]; have := le_abs_self (y 1); linarith)
  rw [hA', hwa, hw1]
  unfold Ξ
  simp only []
  rw [hmt, Real.mul_rpow hzp.le (by linarith), mul_inv, ← div_eq_mul_inv, hzt]
  push_cast
  rw [mul_add, Complex.exp_add]
  ring_nf

omit hA in
lemma part_le (hV : ContDiff ℝ 4 V) (p : ℝ × ℝ × ℝ) {j : ℕ} (hj : j ≤ 4) :
    ‖iteratedFDeriv ℝ j (fun y => Ξ k V (p, y)) 0‖ ≤ ‖iteratedFDeriv ℝ j (Ξ k V) (p, 0)‖ := by
  set L := ContinuousLinearMap.inr ℝ (ℝ × ℝ × ℝ) R2
  have hf : ContDiff ℝ 4 (fun w => Ξ k V ((p, (0 : R2)) + w)) :=
    (Ξ_cd k hV).comp (contDiff_const.add contDiff_id)
  have h1 : (fun y => Ξ k V (p, y)) = (fun w => Ξ k V ((p, (0 : R2)) + w)) ∘ L := by
    ext y; simp [L]
  rw [h1, L.iteratedFDeriv_comp_right hf 0 (by exact_mod_cast hj), iteratedFDeriv_comp_add_left']
  calc _ ≤ ‖iteratedFDeriv ℝ j (Ξ k V) ((p, 0) + L 0)‖ * ∏ _i : Fin j, ‖L‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDeriv ℝ j (Ξ k V) ((p, 0) + L 0)‖ * 1 := by
        gcongr
        exact Finset.prod_le_one (fun _ _ => norm_nonneg _)
          (fun _ _ => ContinuousLinearMap.norm_inr_le_one ℝ _ _)
    _ = _ := by simp [L]

omit hA in
lemma cpt_bd (hV : ContDiff ℝ 4 V) (B : ℝ) {j : ℕ} (hj : j ≤ 4) :
    ∃ C, ∀ p : ℝ × ℝ × ℝ, ‖p‖ ≤ B → ‖iteratedFDeriv ℝ j (fun y => Ξ k V (p, y)) 0‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℝ × ℝ × ℝ) B).exists_bound_of_continuousOn
    (((Ξ_cd k hV).continuous_iteratedFDeriv (by exact_mod_cast hj)).comp
      (continuous_id.prodMk continuous_const : Continuous fun p : ℝ × ℝ × ℝ => (p, (0 : R2)))).continuousOn
  refine ⟨C, fun p hp => (part_le hV p hj).trans ?_⟩
  have := hC p (by simpa using hp)
  simpa using this

lemma main_bd (hδ : 0 < δ) (hV : ContDiff ℝ 4 V) :
    ∃ R C : ℝ, 0 ≤ C ∧ ∀ z : R2, R ≤ |z 0| → 0 < z 1 → z 1 ≤ M →
      ContDiffAt ℝ 4 (Af k) z ∧ ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (Af k) z‖ ≤ C * |z 0| ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C0, h0⟩ := cpt_bd (k := k) hV (1 + M) (j := 0) (by norm_num)
  obtain ⟨C1, h1⟩ := cpt_bd (k := k) hV (1 + M) (j := 1) (by norm_num)
  obtain ⟨C2, h2⟩ := cpt_bd (k := k) hV (1 + M) (j := 2) (by norm_num)
  obtain ⟨C3, h3⟩ := cpt_bd (k := k) hV (1 + M) (j := 3) (by norm_num)
  set C := max (max C0 C1) (max (max C2 C3) 0)
  refine ⟨2 * δ⁻¹ + 2, C, le_max_of_le_right (le_max_right _ _), fun z hz hz1 hz2 => ?_⟩
  have hδi : 0 < δ⁻¹ := inv_pos.mpr hδ
  have hzp : 0 < |z 0| := by linarith
  set c := Complex.exp (Complex.I * k * |z 0|) * ((|z 0| ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) with hc
  set p : ℝ × ℝ × ℝ := (|z 0|⁻¹, z 0 / |z 0|, z 1) with hp
  set g := fun y => Ξ k V (p, y) with hg
  have hev : Af k =ᶠ[𝓝 z] fun w => c * g (w - z) := by
    filter_upwards [Metric.ball_mem_nhds z one_pos] with w hw
    have := loc_id hA (y := w - z) (by linarith) (by linarith) hz1 hz2
      (by rwa [Metric.mem_ball, dist_eq_norm] at hw)
    simpa using this
  have hgc : ContDiff ℝ 4 (fun w => g (w - z)) :=
    (Ξ_cd k hV).comp (contDiff_const.prodMk (contDiff_id.sub contDiff_const))
  have hcd : ContDiffAt ℝ 4 (Af k) z :=
    (contDiffAt_const.mul hgc.contDiffAt).congr_of_eventuallyEq hev
  have hpB : ‖p‖ ≤ 1 + M := by
    have e1 : ‖|z 0|⁻¹‖ ≤ 1 + M := by
      rw [Real.norm_eq_abs, abs_inv, abs_abs]
      have : |z 0|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      linarith
    have e2 : ‖z 0 / |z 0|‖ ≤ 1 + M := by
      rw [Real.norm_eq_abs, abs_div, abs_abs, div_self hzp.ne']; linarith
    have e3 : ‖z 1‖ ≤ 1 + M := by rw [Real.norm_eq_abs, abs_of_pos hz1]; linarith
    simp only [hp, Prod.norm_def]
    exact max_le e1 (max_le e2 e3)
  have hcn : ‖c‖ = |z 0| ^ (-(3 / 2 : ℝ)) := by
    rw [hc, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hzp.le _)]
    have : ‖Complex.exp (Complex.I * k * |z 0|)‖ = 1 := by
      rw [Complex.norm_exp]; simp
    rw [this, one_mul]
  refine ⟨hcd, fun j hj => ?_⟩
  have hE : iteratedFDeriv ℝ j (Af k) z = c • iteratedFDeriv ℝ j g 0 := by
    rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
    have : (fun w => c * g (w - z)) = c • (fun w => g (w - z)) := by ext w; simp
    rw [this, iteratedFDeriv_const_smul_apply (hgc.contDiffAt.of_le (by exact_mod_cast (by omega : j ≤ 4))),
      iteratedFDeriv_comp_sub, sub_self]
  have hb : ‖iteratedFDeriv ℝ j g 0‖ ≤ C := by
    interval_cases j
    · exact (h0 p hpB).trans (by simp [C])
    · exact (h1 p hpB).trans (by simp [C])
    · exact (h2 p hpB).trans (by simp [C])
    · exact (h3 p hpB).trans (by simp [C])
  rw [hE, norm_smul, hcn, mul_comm]
  gcongr

end

end PFR

lemma PFR_key {x : ℝ} (hx : 1 ≤ x) : x ^ (-(3 / 2 : ℝ)) ≤ 3 * (1 + x) ^ (-(3 / 2 : ℝ)) := by
  have hx0 : 0 < x := by linarith
  have h1 : (2 * x) ^ (-(3 / 2 : ℝ)) ≤ (1 + x) ^ (-(3 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
  have h2 : (2 * x) ^ (-(3 / 2 : ℝ)) = (2 : ℝ) ^ (-(3 / 2 : ℝ)) * x ^ (-(3 / 2 : ℝ)) :=
    Real.mul_rpow (by norm_num) hx0.le
  have h3 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 3 := by
    have e : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
        Real.sqrt_eq_rpow]
    rw [e]; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have h4 : 1 ≤ 3 * (2 : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [Real.rpow_neg (by norm_num)]
    have : 0 < (2 : ℝ) ^ (3 / 2 : ℝ) := by positivity
    rw [← div_eq_mul_inv, le_div_iff₀ this]; linarith
  have h5 : 0 ≤ x ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hx0.le _
  calc x ^ (-(3 / 2 : ℝ)) ≤ 3 * (2 : ℝ) ^ (-(3 / 2 : ℝ)) * x ^ (-(3 / 2 : ℝ)) := by nlinarith
    _ = 3 * (2 * x) ^ (-(3 / 2 : ℝ)) := by rw [h2]; ring
    _ ≤ 3 * (1 + x) ^ (-(3 / 2 : ℝ)) := by gcongr

theorem solution (k : ℝ) (hk : 0 < k) (M : ℝ) :
    ∃ R C : ℝ, ∀ z : R2, R ≤ |z 0| → 0 < z 1 → z 1 ≤ M → ∀ u : R2, ‖u‖ ≤ 1 →
      ContDiffAt ℝ 4 (fun z => Pimp k 1 z + (1 + Complex.I) / (2 * Real.sqrt (Real.pi * k)) *
        Complex.exp (Complex.I * k * ‖z‖) * ((‖z‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) z ∧
      ‖Pimp k 1 z + (1 + Complex.I) / (2 * Real.sqrt (Real.pi * k)) *
        Complex.exp (Complex.I * k * ‖z‖) * ((‖z‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)‖ ≤ C * (1 + |z 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun z => Pimp k 1 z + (1 + Complex.I) / (2 * Real.sqrt (Real.pi * k)) *
        Complex.exp (Complex.I * k * ‖z‖) * ((‖z‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) z‖ ≤ C * (1 + |z 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun z' => fderiv ℝ (fun z => Pimp k 1 z + (1 + Complex.I) / (2 * Real.sqrt (Real.pi * k)) *
        Complex.exp (Complex.I * k * ‖z‖) * ((‖z‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) z') z‖ ≤ C * (1 + |z 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun z' => fderiv ℝ (fun z => Pimp k 1 z + (1 + Complex.I) / (2 * Real.sqrt (Real.pi * k)) *
        Complex.exp (Complex.I * k * ‖z‖) * ((‖z‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) z' u) z‖ ≤ C * (1 + |z 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun z'' => fderiv ℝ (fun z' => fderiv ℝ (fun z => Pimp k 1 z + (1 + Complex.I) / (2 * Real.sqrt (Real.pi * k)) *
        Complex.exp (Complex.I * k * ‖z‖) * ((‖z‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) z' u) z'') z‖ ≤ C * (1 + |z 0|) ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨δ, hδ, V, hV, hA⟩ := Pimp_far_field_profile k hk M
  obtain ⟨R, C, hC, hm⟩ := PFR.main_bd (k := k) (M := M) hA hδ hV
  refine ⟨max R 1, 3 * C, fun z hz hz1 hz2 u hu => ?_⟩
  obtain ⟨hcd, hb⟩ := hm z (le_of_max_le_left hz) hz1 hz2
  have hz1' : 1 ≤ |z 0| := le_of_max_le_right hz
  have hb' : ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (PFR.Af k) z‖ ≤ 3 * C * (1 + |z 0|) ^ (-(3 / 2 : ℝ)) :=
    fun j hj => (hb j hj).trans (by
      calc C * |z 0| ^ (-(3 / 2 : ℝ)) ≤ C * (3 * (1 + |z 0|) ^ (-(3 / 2 : ℝ))) := by
            gcongr; exact PFR_key hz1'
        _ = _ := by ring)
  obtain ⟨n1, n2, n3, n4⟩ := PFR.nb (PFR.Af k) z u hcd hu _ (hb' 1 (by norm_num))
    (hb' 2 (by norm_num)) (hb' 3 (by norm_num))
  have n0 := hb' 0 (by norm_num)
  rw [norm_iteratedFDeriv_zero] at n0
  exact ⟨hcd, n0, n1, n2, n3, n4⟩
