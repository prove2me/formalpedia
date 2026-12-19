-- Prove2me | solution 1 for FiniteEnergyPlane.norm_le_rpow_of_cylEndAt_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-18T20:52:18.029687+00:00
-- url     : https://prove2.me/submissions/c153f747-a308-400e-9c48-0171c868279e

import Definitions.hex_10.hex_9f.Def_FiniteEnergyPlane_Winding
import Mathlib



namespace FiniteEnergyPlane

open Set Metric Filter Topology
open scoped ContDiff Real

noncomputable section

namespace DCYT

def ι : ℝ × ℝ →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (1 : ℂ) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight Complex.I

lemma ι_apply (q : ℝ × ℝ) : ι q = (q.1 : ℂ) + (q.2 : ℂ) * Complex.I := by
  simp [ι, Complex.real_smul]

lemma norm_ι_le (v : ℝ × ℝ) : ‖ι v‖ ≤ 2 * ‖v‖ := by
  rw [ι_apply]
  have h1 := norm_fst_le v
  have h2 := norm_snd_le v
  calc ‖(v.1 : ℂ) + (v.2 : ℂ) * Complex.I‖ ≤ ‖(v.1 : ℂ)‖ + ‖(v.2 : ℂ) * Complex.I‖ :=
        norm_add_le _ _
    _ = ‖v.1‖ + ‖v.2‖ := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Complex.norm_real]
    _ ≤ 2 * ‖v‖ := by linarith

lemma cyl_eq (z : ℂ) (q : ℝ × ℝ) :
    cylEndAt z q.1 q.2 = z + Complex.exp (-(2 * π : ℂ) * ι q) := by
  rw [ι_apply]
  simp only [cylEndAt, cwLoop]
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 2
  push_cast
  ring

lemma norm_cyl_sub (z : ℂ) (q : ℝ × ℝ) :
    ‖cylEndAt z q.1 q.2 - z‖ = Real.exp (-(2 * π * q.1)) := by
  rw [cyl_eq, add_sub_cancel_left, Complex.norm_exp, ι_apply]
  congr 1
  simp [Complex.mul_re]

lemma hasFDerivAt_cyl (z : ℂ) (q : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => cylEndAt z q.1 q.2)
      ((-(2 * π : ℂ) * Complex.exp (-(2 * π : ℂ) * ι q)) • ι) q := by
  have hfun : (fun q : ℝ × ℝ => cylEndAt z q.1 q.2) =
      (fun y : ℂ => z + Complex.exp (-(2 * π : ℂ) * y)) ∘ ι := funext fun q => cyl_eq z q
  rw [hfun]
  have hg : HasDerivAt (fun y : ℂ => z + Complex.exp (-(2 * π : ℂ) * y))
      (0 + Complex.exp (-(2 * π : ℂ) * ι q) * (-(2 * π : ℂ) * 1)) (ι q) :=
    (hasDerivAt_const (ι q) z).add (HasDerivAt.cexp (HasDerivAt.const_mul (-(2 * π : ℂ))
      (hasDerivAt_id' (ι q))))
  refine ((hg.hasFDerivAt.restrictScalars ℝ).comp q ι.hasFDerivAt).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.one_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, zero_add]
  ring

/-- `w = 1 / λ` where `λ` is the derivative factor of the cylinder map. -/
lemma hasFDerivAt_w (q : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => -((2 * π : ℂ)⁻¹) * Complex.exp ((2 * π : ℂ) * ι q))
      (((2 * π : ℂ) * (-((2 * π : ℂ)⁻¹) * Complex.exp ((2 * π : ℂ) * ι q))) • ι) q := by
  have hfun : (fun q : ℝ × ℝ => -((2 * π : ℂ)⁻¹) * Complex.exp ((2 * π : ℂ) * ι q)) =
      (fun y : ℂ => -((2 * π : ℂ)⁻¹) * Complex.exp ((2 * π : ℂ) * y)) ∘ ι := rfl
  rw [hfun]
  have hg : HasDerivAt (fun y : ℂ => -((2 * π : ℂ)⁻¹) * Complex.exp ((2 * π : ℂ) * y))
      (-((2 * π : ℂ)⁻¹) * (Complex.exp ((2 * π : ℂ) * ι q) * ((2 * π : ℂ) * 1))) (ι q) :=
    HasDerivAt.const_mul _ (HasDerivAt.cexp (HasDerivAt.const_mul (2 * π : ℂ)
      (hasDerivAt_id' (ι q))))
  refine ((hg.hasFDerivAt.restrictScalars ℝ).comp q ι.hasFDerivAt).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.one_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, zero_add]
  ring

lemma norm_two_pi : ‖(2 * π : ℂ)‖ = 2 * π := by
  rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by positivity)]

lemma norm_w (q : ℝ × ℝ) :
    ‖-((2 * π : ℂ)⁻¹) * Complex.exp ((2 * π : ℂ) * ι q)‖ =
      (2 * π)⁻¹ * Real.exp (2 * π * q.1) := by
  rw [norm_mul, norm_neg, norm_inv, norm_two_pi, Complex.norm_exp, ι_apply]
  congr 2
  simp [Complex.mul_re]

lemma lam_mul_w (q : ℝ × ℝ) :
    (-(2 * π : ℂ) * Complex.exp (-(2 * π : ℂ) * ι q)) *
      (-((2 * π : ℂ)⁻¹) * Complex.exp ((2 * π : ℂ) * ι q)) = 1 := by
  have h2π : (2 * π : ℂ) ≠ 0 := by
    have : (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) := by push_cast; ring
    rw [this]; exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
  calc (-(2 * π : ℂ) * Complex.exp (-(2 * π : ℂ) * ι q)) *
        (-((2 * π : ℂ)⁻¹) * Complex.exp ((2 * π : ℂ) * ι q))
      = ((2 * π : ℂ) * (2 * π : ℂ)⁻¹) *
          Complex.exp (-(2 * π : ℂ) * ι q + (2 * π : ℂ) * ι q) := by
        rw [Complex.exp_add]; ring
    _ = 1 := by
        rw [mul_inv_cancel₀ h2π, show -(2 * π : ℂ) * ι q + (2 * π : ℂ) * ι q = 0 by ring,
          Complex.exp_zero, one_mul]

end DCYT

open DCYT in
theorem norm_le_rpow_of_cylEndAt_bounds_aux {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : ℂ → E) (Θ : E → E →L[ℝ] F) (z : ℂ) (r : ℝ) (hr : 0 < r)
    (hu : ∀ ζ ∈ ball z r \ {z}, DifferentiableAt ℝ u ζ)
    (hπ : ∀ ζ ∈ ball z r \ {z},
      DifferentiableAt ℝ (fun ζ' => Θ (u ζ') (fderiv ℝ u ζ' 1)) ζ)
    (N : ℂ → ℝ) (b C S : ℝ)
    (hcyl : ∀ v ∈ ({((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ))} : Set (ℝ × ℝ)), ∀ s ≥ S, ∀ t : ℝ,
      DifferentiableAt ℝ (fun q : ℝ × ℝ => Θ (u (cylEndAt z q.1 q.2))
        (fderiv ℝ (fun q' : ℝ × ℝ => u (cylEndAt z q'.1 q'.2)) q v)) (s, t) ∧
      ‖Θ (u (cylEndAt z s t))
        (fderiv ℝ (fun q' : ℝ × ℝ => u (cylEndAt z q'.1 q'.2)) (s, t) v)‖ ≤
          C * N (cylEndAt z s t) * Real.exp (-(b * s)) ∧
      ‖fderiv ℝ (fun q : ℝ × ℝ => Θ (u (cylEndAt z q.1 q.2))
        (fderiv ℝ (fun q' : ℝ × ℝ => u (cylEndAt z q'.1 q'.2)) q v)) (s, t)‖ ≤
          C * N (cylEndAt z s t) * Real.exp (-(b * s))) :
    ∃ δ > (0 : ℝ), ∃ K : ℝ, ∀ ζ : ℂ, 0 < ‖ζ - z‖ → ‖ζ - z‖ < δ →
      ‖Θ (u ζ) (fderiv ℝ u ζ 1)‖ ≤ K * N ζ * ‖ζ - z‖ ^ (b / (2 * π) - 1) ∧
      ‖fderiv ℝ (fun ζ' => Θ (u ζ') (fderiv ℝ u ζ' 1)) ζ‖ ≤
        K * N ζ * ‖ζ - z‖ ^ (b / (2 * π) - 2) := by
  have hpi := Real.pi_pos
  set c : ℝ × ℝ → ℂ := fun q => cylEndAt z q.1 q.2 with hc
  set U : ℝ × ℝ → E := fun q => u (cylEndAt z q.1 q.2) with hU
  set P : ℂ → F := fun ζ' => Θ (u ζ') (fderiv ℝ u ζ' 1) with hP
  set Ξ : ℝ × ℝ → ℝ × ℝ → F := fun v q => Θ (u (cylEndAt z q.1 q.2)) (fderiv ℝ U q v) with hΞ
  set lam : ℝ × ℝ → ℂ := fun q => -(2 * π : ℂ) * Complex.exp (-(2 * π : ℂ) * ι q) with hlam
  set w : ℝ × ℝ → ℂ := fun q => -((2 * π : ℂ)⁻¹) * Complex.exp ((2 * π : ℂ) * ι q) with hw
  set Q : Set (ℝ × ℝ) := {q | Real.exp (-(2 * π * q.1)) < r} with hQdef
  have hQo : IsOpen Q := isOpen_lt (by fun_prop) continuous_const
  have hQ : ∀ q ∈ Q, c q ∈ ball z r \ {z} := by
    intro q hq
    refine ⟨by rw [mem_ball, dist_eq_norm, hc]; simp only; rw [norm_cyl_sub]; exact hq, ?_⟩
    intro h
    rw [mem_singleton_iff] at h
    have := norm_cyl_sub z q
    simp only [hc] at h
    rw [h, sub_self, norm_zero] at this
    exact (Real.exp_pos _).ne this
  have hDU : ∀ q ∈ Q, ∀ v, fderiv ℝ U q v = fderiv ℝ u (c q) (lam q * ι v) := by
    intro q hq v
    have h := ((hu _ (hQ q hq)).hasFDerivAt.comp q (hasFDerivAt_cyl z q)).fderiv
    have : fderiv ℝ U q = (fderiv ℝ u (c q)).comp (lam q • ι) := h
    rw [this]
    rfl
  have hid : ∀ q ∈ Q, P (c q) = (w q).re • Ξ (1, 0) q + (w q).im • Ξ (0, 1) q := by
    intro q hq
    have h1 : (1 : ℂ) = (w q).re • (lam q * ι (1, 0)) + (w q).im • (lam q * ι (0, 1)) := by
      rw [ι_apply, ι_apply]
      simp only [Complex.ofReal_one, Complex.ofReal_zero, zero_mul, add_zero, one_mul, zero_add,
        Complex.real_smul]
      have h := lam_mul_w q
      calc (1 : ℂ) = lam q * w q := h.symm
        _ = lam q * ((w q).re + (w q).im * Complex.I) := by rw [Complex.re_add_im]
        _ = _ := by ring
    simp only [hP, hΞ]
    rw [hDU q hq, hDU q hq, h1, map_add, map_smul, map_smul, map_add, map_smul, map_smul]
  -- constants
  set k₁ : ℝ := 2 * (2 * π)⁻¹ + 2 * (1 + 4 * π) * ((2 * π)⁻¹) ^ 2 with hk₁
  have hk₁a : 2 * (2 * π)⁻¹ ≤ k₁ := by
    have : 0 ≤ 2 * (1 + 4 * π) * ((2 * π)⁻¹) ^ 2 := by positivity
    linarith
  have hk₁b : 2 * (1 + 4 * π) * ((2 * π)⁻¹) ^ 2 ≤ k₁ := by
    have : 0 ≤ 2 * (2 * π)⁻¹ := by positivity
    linarith
  refine ⟨min (Real.exp (-(2 * π * S))) r, lt_min (Real.exp_pos _) hr, k₁ * C,
    fun ζ h0 hδ => ?_⟩
  have hz0 : ζ - z ≠ 0 := norm_pos_iff.1 h0
  set σ : ℂ := -Complex.log (ζ - z) / (2 * π : ℂ) with hσ
  set p : ℝ × ℝ := (σ.re, σ.im) with hp
  have hιp : ι p = σ := by rw [ι_apply]; exact Complex.re_add_im σ
  have h2π : (2 * π : ℂ) ≠ 0 := by
    have : (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) := by push_cast; ring
    rw [this]; exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
  have hcp : c p = ζ := by
    simp only [hc]
    rw [cyl_eq, hιp, hσ, show -(2 * π : ℂ) * (-Complex.log (ζ - z) / (2 * π : ℂ)) =
      Complex.log (ζ - z) by field_simp, Complex.exp_log hz0]
    ring
  have hρ : ‖ζ - z‖ = Real.exp (-(2 * π * p.1)) := by
    rw [← hcp]; exact norm_cyl_sub z p
  have hpS : S ≤ p.1 := by
    have h1 : Real.exp (-(2 * π * p.1)) < Real.exp (-(2 * π * S)) := by
      rw [← hρ]; exact hδ.trans_le (min_le_left _ _)
    rw [Real.exp_lt_exp] at h1
    nlinarith
  have hpQ : p ∈ Q := by
    show Real.exp (-(2 * π * p.1)) < r
    rw [← hρ]; exact hδ.trans_le (min_le_right _ _)
  have hmem10 : ((1 : ℝ), (0 : ℝ)) ∈ ({((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ))} : Set (ℝ × ℝ)) :=
    Or.inl rfl
  have hmem01 : ((0 : ℝ), (1 : ℝ)) ∈ ({((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ))} : Set (ℝ × ℝ)) :=
    Or.inr rfl
  obtain ⟨hd1, hb1, hD1⟩ := hcyl _ hmem10 p.1 hpS p.2
  obtain ⟨hd2, hb2, hD2⟩ := hcyl _ hmem01 p.1 hpS p.2
  have hpp : ((p.1, p.2) : ℝ × ℝ) = p := rfl
  rw [hpp] at hd1 hb1 hD1 hd2 hb2 hD2
  have hNc : N (cylEndAt z p.1 p.2) = N ζ := by rw [← hcp]
  rw [hNc] at hb1 hD1 hb2 hD2
  set e : ℝ := Real.exp (-(b * p.1)) with he
  set A : ℝ := C * N ζ with hA
  have hepos : 0 < e := Real.exp_pos _
  have hA0 : 0 ≤ A := by
    have : 0 ≤ A * e := (norm_nonneg _).trans hb1
    exact nonneg_of_mul_nonneg_left this hepos
  set W : ℝ := (2 * π)⁻¹ * Real.exp (2 * π * p.1) with hW
  have hWn : ‖w p‖ = W := norm_w p
  have hW0 : 0 ≤ W := by positivity
  have hre : |(w p).re| ≤ W := hWn ▸ Complex.abs_re_le_norm _
  have him : |(w p).im| ≤ W := hWn ▸ Complex.abs_im_le_norm _
  -- value bound
  have hval : ‖P ζ‖ ≤ 2 * W * (A * e) := by
    rw [← hcp, hid p hpQ]
    calc ‖(w p).re • Ξ (1, 0) p + (w p).im • Ξ (0, 1) p‖
        ≤ |(w p).re| * ‖Ξ (1, 0) p‖ + |(w p).im| * ‖Ξ (0, 1) p‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ W * (A * e) + W * (A * e) := by
          apply add_le_add
          · exact mul_le_mul hre hb1 (norm_nonneg _) hW0
          · exact mul_le_mul him hb2 (norm_nonneg _) hW0
      _ = 2 * W * (A * e) := by ring
  -- derivative of the coefficients
  have hwd := hasFDerivAt_w p
  have hred : HasFDerivAt (fun q => (w q).re)
      (Complex.reCLM.comp (((2 * π : ℂ) * w p) • ι)) p :=
    Complex.reCLM.hasFDerivAt.comp p hwd
  have himd : HasFDerivAt (fun q => (w q).im)
      (Complex.imCLM.comp (((2 * π : ℂ) * w p) • ι)) p :=
    Complex.imCLM.hasFDerivAt.comp p hwd
  have hLw : ‖(((2 * π : ℂ) * w p) • ι)‖ ≤ 4 * π * W := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [ContinuousLinearMap.smul_apply, norm_smul, norm_mul, norm_two_pi, hWn]
    calc 2 * π * W * ‖ι v‖ ≤ 2 * π * W * (2 * ‖v‖) :=
          mul_le_mul_of_nonneg_left (norm_ι_le v) (by positivity)
      _ = 4 * π * W * ‖v‖ := by ring
  have hreL : ‖Complex.reCLM.comp (((2 * π : ℂ) * w p) • ι)‖ ≤ 4 * π * W :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (by rw [Complex.reCLM_norm, one_mul]; exact hLw)
  have himL : ‖Complex.imCLM.comp (((2 * π : ℂ) * w p) • ι)‖ ≤ 4 * π * W :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (by rw [Complex.imCLM_norm, one_mul]; exact hLw)
  have hR := (hred.smul hd1.hasFDerivAt).add (himd.smul hd2.hasFDerivAt)
  have hev : (fun q => P (c q)) =ᶠ[𝓝 p]
      fun q => (w q).re • Ξ (1, 0) q + (w q).im • Ξ (0, 1) q :=
    Filter.eventually_of_mem (hQo.mem_nhds hpQ) fun q hq => hid q hq
  have hπd : DifferentiableAt ℝ P (c p) := by rw [hcp]; exact hπ ζ (hcp ▸ hQ p hpQ)
  have hL1 := hπd.hasFDerivAt.comp p (hasFDerivAt_cyl z p)
  have hL2 := hR.congr_of_eventuallyEq hev
  have huniq := hL1.unique hL2
  set L := (w p).re • fderiv ℝ (Ξ (1, 0)) p +
      (Complex.reCLM.comp (((2 * π : ℂ) * w p) • ι)).smulRight (Ξ (1, 0) p) +
      ((w p).im • fderiv ℝ (Ξ (0, 1)) p +
      (Complex.imCLM.comp (((2 * π : ℂ) * w p) • ι)).smulRight (Ξ (0, 1) p)) with hLdef
  have hLb : ‖L‖ ≤ 2 * (1 + 4 * π) * W * (A * e) := by
    rw [hLdef]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_
    rw [norm_smul, norm_smul, ContinuousLinearMap.norm_smulRight_apply,
      ContinuousLinearMap.norm_smulRight_apply, Real.norm_eq_abs, Real.norm_eq_abs]
    have hb1' : ‖Ξ (1, 0) p‖ ≤ A * e := hb1
    have hb2' : ‖Ξ (0, 1) p‖ ≤ A * e := hb2
    have hD1' : ‖fderiv ℝ (Ξ (1, 0)) p‖ ≤ A * e := hD1
    have hD2' : ‖fderiv ℝ (Ξ (0, 1)) p‖ ≤ A * e := hD2
    have hAe : 0 ≤ A * e := mul_nonneg hA0 hepos.le
    have t1 := mul_le_mul hre hD1' (norm_nonneg _) hW0
    have t2 := mul_le_mul hreL hb1' (norm_nonneg _) (by positivity)
    have t3 := mul_le_mul him hD2' (norm_nonneg _) hW0
    have t4 := mul_le_mul himL hb2' (norm_nonneg _) (by positivity)
    nlinarith
  have hDP : ‖fderiv ℝ P ζ‖ ≤ ‖L‖ * W := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
    set v : ℝ × ℝ := ((h * w p).re, (h * w p).im) with hv
    have hιv : ι v = h * w p := by rw [ι_apply]; exact Complex.re_add_im _
    have hLv : (fderiv ℝ P ζ) h = L v := by
      have : (fderiv ℝ P (c p)).comp (lam p • ι) v = L v := by rw [huniq]
      rw [hcp] at this
      rw [← this, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, hιv,
        smul_eq_mul, show lam p * (h * w p) = h * (lam p * w p) by ring, lam_mul_w, mul_one]
    have hvn : ‖v‖ ≤ ‖h‖ * W := by
      rw [← hWn, ← norm_mul]
      refine max_le ?_ ?_
      · exact Complex.abs_re_le_norm _
      · exact Complex.abs_im_le_norm _
    rw [hLv]
    calc ‖L v‖ ≤ ‖L‖ * ‖v‖ := L.le_opNorm v
      _ ≤ ‖L‖ * (‖h‖ * W) := mul_le_mul_of_nonneg_left hvn (norm_nonneg _)
      _ = ‖L‖ * W * ‖h‖ := by ring
  -- conversion to powers of ρ
  have hρpos : 0 < ‖ζ - z‖ := h0
  have hpow1 : W * e = (2 * π)⁻¹ * ‖ζ - z‖ ^ (b / (2 * π) - 1) := by
    rw [Real.rpow_def_of_pos hρpos, hρ, Real.log_exp, hW, he, mul_assoc, ← Real.exp_add]
    congr 2
    field_simp
    ring
  have hpow2 : W * W * e = ((2 * π)⁻¹) ^ 2 * ‖ζ - z‖ ^ (b / (2 * π) - 2) := by
    rw [Real.rpow_def_of_pos hρpos, hρ, Real.log_exp, hW, he]
    rw [show (2 * π)⁻¹ * Real.exp (2 * π * p.1) * ((2 * π)⁻¹ * Real.exp (2 * π * p.1)) *
        Real.exp (-(b * p.1)) = ((2 * π)⁻¹) ^ 2 * (Real.exp (2 * π * p.1) *
          Real.exp (2 * π * p.1) * Real.exp (-(b * p.1))) by ring, ← Real.exp_add,
        ← Real.exp_add]
    congr 2
    field_simp
    ring
  have hrp1 : 0 ≤ ‖ζ - z‖ ^ (b / (2 * π) - 1) := Real.rpow_nonneg (norm_nonneg _) _
  have hrp2 : 0 ≤ ‖ζ - z‖ ^ (b / (2 * π) - 2) := Real.rpow_nonneg (norm_nonneg _) _
  constructor
  · calc ‖P ζ‖ ≤ 2 * W * (A * e) := hval
      _ = 2 * (2 * π)⁻¹ * A * ‖ζ - z‖ ^ (b / (2 * π) - 1) := by
          rw [show 2 * W * (A * e) = 2 * A * (W * e) by ring, hpow1]; ring
      _ ≤ k₁ * A * ‖ζ - z‖ ^ (b / (2 * π) - 1) := by
          apply mul_le_mul_of_nonneg_right _ hrp1
          exact mul_le_mul_of_nonneg_right hk₁a hA0
      _ = k₁ * C * N ζ * ‖ζ - z‖ ^ (b / (2 * π) - 1) := by rw [hA]; ring
  · calc ‖fderiv ℝ P ζ‖ ≤ ‖L‖ * W := hDP
      _ ≤ 2 * (1 + 4 * π) * W * (A * e) * W := mul_le_mul_of_nonneg_right hLb hW0
      _ = 2 * (1 + 4 * π) * A * (W * W * e) := by ring
      _ = 2 * (1 + 4 * π) * ((2 * π)⁻¹) ^ 2 * A * ‖ζ - z‖ ^ (b / (2 * π) - 2) := by
          rw [hpow2]; ring
      _ ≤ k₁ * A * ‖ζ - z‖ ^ (b / (2 * π) - 2) := by
          apply mul_le_mul_of_nonneg_right _ hrp2
          exact mul_le_mul_of_nonneg_right hk₁b hA0
      _ = k₁ * C * N ζ * ‖ζ - z‖ ^ (b / (2 * π) - 2) := by rw [hA]; ring

end

end FiniteEnergyPlane

open FiniteEnergyPlane

open Set Metric Filter Topology
open scoped ContDiff Real

theorem solution {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : ℂ → E) (Θ : E → E →L[ℝ] F) (z : ℂ) (r : ℝ) (hr : 0 < r)
    (hu : ∀ ζ ∈ ball z r \ {z}, DifferentiableAt ℝ u ζ)
    (hπ : ∀ ζ ∈ ball z r \ {z},
      DifferentiableAt ℝ (fun ζ' => Θ (u ζ') (fderiv ℝ u ζ' 1)) ζ)
    (N : ℂ → ℝ) (b C S : ℝ)
    (hcyl : ∀ v ∈ ({((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ))} : Set (ℝ × ℝ)), ∀ s ≥ S, ∀ t : ℝ,
      DifferentiableAt ℝ (fun q : ℝ × ℝ => Θ (u (cylEndAt z q.1 q.2))
        (fderiv ℝ (fun q' : ℝ × ℝ => u (cylEndAt z q'.1 q'.2)) q v)) (s, t) ∧
      ‖Θ (u (cylEndAt z s t))
        (fderiv ℝ (fun q' : ℝ × ℝ => u (cylEndAt z q'.1 q'.2)) (s, t) v)‖ ≤
          C * N (cylEndAt z s t) * Real.exp (-(b * s)) ∧
      ‖fderiv ℝ (fun q : ℝ × ℝ => Θ (u (cylEndAt z q.1 q.2))
        (fderiv ℝ (fun q' : ℝ × ℝ => u (cylEndAt z q'.1 q'.2)) q v)) (s, t)‖ ≤
          C * N (cylEndAt z s t) * Real.exp (-(b * s))) :
    ∃ δ > (0 : ℝ), ∃ K : ℝ, ∀ ζ : ℂ, 0 < ‖ζ - z‖ → ‖ζ - z‖ < δ →
      ‖Θ (u ζ) (fderiv ℝ u ζ 1)‖ ≤ K * N ζ * ‖ζ - z‖ ^ (b / (2 * π) - 1) ∧
      ‖fderiv ℝ (fun ζ' => Θ (u ζ') (fderiv ℝ u ζ' 1)) ζ‖ ≤
        K * N ζ * ‖ζ - z‖ ^ (b / (2 * π) - 2) :=
  norm_le_rpow_of_cylEndAt_bounds_aux u Θ z r hr hu hπ N b C S hcyl
