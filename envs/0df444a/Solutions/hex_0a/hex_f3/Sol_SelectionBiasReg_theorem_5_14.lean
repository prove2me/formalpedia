-- Prove2me | solution 1 for SelectionBiasReg.theorem_5_14
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:34:15.751622+00:00
-- url     : https://prove2.me/submissions/0632d4c1-a820-4719-a1ff-52c4577cc5e9

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model
import Definitions.hex_06.hex_51.Def_SelectionBiasReg_Estimation
import Definitions.hex_ff.hex_e8.Def_SelectionBiasReg_Classical
import Definitions.hex_55.hex_56.Def_SelectionBiasReg_IV

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SelectionBiasReg.IVProofA

lemma holder_half {α : Type*} [MeasurableSpace α] (μ : Measure α) {g h : α → ℝ≥0∞}
    (hg : AEMeasurable g μ) (hh : AEMeasurable h μ) :
    ∫⁻ a, g a ^ (1/2:ℝ) * h a ^ (1/2:ℝ) ∂μ ≤
      (∫⁻ a, g a ∂μ) ^ (1/2:ℝ) * (∫⁻ a, h a ∂μ) ^ (1/2:ℝ) := by
  have := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (hg.pow_const (1/2:ℝ)) (hh.pow_const (1/2:ℝ))
  have e : ∀ x : ℝ≥0∞, (x ^ (1/2:ℝ)) ^ (2:ℝ) = x := fun x => by
    rw [← ENNReal.rpow_mul]; norm_num
  simp only [Pi.mul_apply, e] at this
  simpa using this

lemma ofReal_sqrt_split (y r : ℝ) (hr : 0 ≤ r) :
    ENNReal.ofReal (|y| * r) =
      ENNReal.ofReal (y ^ 2 * r) ^ (1/2:ℝ) * ENNReal.ofReal r ^ (1/2:ℝ) := by
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg hr (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_mul (sq_nonneg y), Real.sqrt_sq_eq_abs,
    mul_assoc, Real.mul_self_sqrt hr]

lemma ofReal_abs_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℝ}
    (hg : Integrable g μ) :
    ENNReal.ofReal |∫ a, g a ∂μ| ≤ ∫⁻ a, ENNReal.ofReal |g a| ∂μ := by
  rw [← ofReal_integral_eq_lintegral_ofReal hg.abs (ae_of_all _ fun a => abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (abs_integral_le_integral_abs)

lemma ofReal_rpow_half (x : ℝ) : ENNReal.ofReal x ^ (1/2:ℝ) = ENNReal.ofReal (Real.sqrt x) := by
  rcases le_or_gt 0 x with hx | hx
  · rw [ENNReal.ofReal_rpow_of_nonneg hx (by norm_num), Real.sqrt_eq_rpow]
  · rw [ENNReal.ofReal_of_nonpos hx.le, Real.sqrt_eq_zero'.2 hx.le, ENNReal.ofReal_zero,
      ENNReal.zero_rpow_of_pos (by norm_num)]

lemma integrable_y_mul {k : ℝ → ℝ} (hk0 : ∀ y, 0 ≤ k y) (hkm : Measurable k)
    (hki : Integrable k) (hB : ∫⁻ y, ENNReal.ofReal (y ^ 2 * k y) < ⊤) :
    Integrable (fun y => y * k y) := by
  have h2 : Integrable (fun y => y ^ 2 * k y) :=
    ⟨(by fun_prop : Measurable fun y => y ^ 2 * k y).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => by have := hk0 y; positivity)).2 hB⟩
  refine (h2.add hki).mono' (by fun_prop : Measurable fun y => y * k y).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  have hy : |y| ≤ y ^ 2 + 1 := by nlinarith [sq_abs y, sq_nonneg (|y| - 1), abs_nonneg y]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hk0 y)]
  have := mul_le_mul_of_nonneg_right hy (hk0 y)
  simp only [Pi.add_apply]; linarith

lemma real_bound {a a' p p' η : ℝ} (hη : 0 < η) (hp : η ≤ p) (hp' : η ≤ p') :
    |a / p - a' / p'| ≤ (1 / η) * |a - a'| + (1 / η ^ 2) * (|a'| * |p - p'|) := by
  have hp0 : 0 < p := lt_of_lt_of_le hη hp
  have hp0' : 0 < p' := lt_of_lt_of_le hη hp'
  have e : a / p - a' / p' = (a - a') / p + a' * (p' - p) / (p * p') := by
    field_simp; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_div, abs_mul, abs_of_pos hp0, abs_of_pos (mul_pos hp0 hp0'), abs_sub_comm p' p]
  gcongr
  · rw [div_eq_mul_inv, mul_comm]; gcongr; rw [one_div]
    exact inv_anti₀ hη hp
  · rw [div_eq_mul_inv, mul_comm (1 / η ^ 2)]; gcongr
    rw [one_div]; apply inv_anti₀ (by positivity)
    nlinarith

/-- The per-covariate bound of Step 1. -/
lemma ptwise {k k' : ℝ → ℝ} {η : ℝ} (hη : 0 < η)
    (hk0 : ∀ y, 0 ≤ k y) (hk'0 : ∀ y, 0 ≤ k' y) (hkm : Measurable k) (hk'm : Measurable k')
    (hki : Integrable k) (hk'i : Integrable k') (hyk : Integrable fun y => y * k y)
    (hyk' : Integrable fun y => y * k' y)
    (hp : η ≤ ∫ y, k y) (hp' : η ≤ ∫ y, k' y) (hl : ∫⁻ y, ENNReal.ofReal (k y) ≤ 1)
    (hl' : ∫⁻ y, ENNReal.ofReal (k' y) ≤ 1) :
    ENNReal.ofReal |(∫ y, y * k y) / (∫ y, k y) - (∫ y, y * k' y) / (∫ y, k' y)| ≤
      ENNReal.ofReal (1 / η) * ((∫⁻ y, ENNReal.ofReal (y ^ 2 * |k y - k' y|)) ^ (1/2:ℝ) *
          (∫⁻ y, ENNReal.ofReal |k y - k' y|) ^ (1/2:ℝ)) +
        ENNReal.ofReal (1 / η ^ 2) * ((∫⁻ y, ENNReal.ofReal (y ^ 2 * k' y)) ^ (1/2:ℝ) *
          (∫⁻ y, ENNReal.ofReal |k y - k' y|) ^ (1/2:ℝ)) := by
  set a := ∫ y, y * k y
  set a' := ∫ y, y * k' y
  set p := ∫ y, k y
  set p' := ∫ y, k' y
  set P := ∫⁻ y, ENNReal.ofReal |k y - k' y|
  have hpofr : ENNReal.ofReal p = ∫⁻ y, ENNReal.ofReal (k y) :=
    ofReal_integral_eq_lintegral_ofReal hki (ae_of_all _ hk0)
  have hp'ofr : ENNReal.ofReal p' = ∫⁻ y, ENNReal.ofReal (k' y) :=
    ofReal_integral_eq_lintegral_ofReal hk'i (ae_of_all _ hk'0)
  have hp1 : p ≤ 1 := by
    have := hpofr ▸ hl
    exact (ENNReal.ofReal_le_one).1 this
  have hp'1 : p' ≤ 1 := by
    have := hp'ofr ▸ hl'
    exact (ENNReal.ofReal_le_one).1 this
  -- bound on |a - a'|
  have hA : ENNReal.ofReal |a - a'| ≤
      (∫⁻ y, ENNReal.ofReal (y ^ 2 * |k y - k' y|)) ^ (1/2:ℝ) * P ^ (1/2:ℝ) := by
    have e1 : a - a' = ∫ y, (y * k y - y * k' y) := (integral_sub hyk hyk').symm
    rw [e1]
    refine (ofReal_abs_integral_le (hyk.sub hyk')).trans ?_
    have e2 : ∀ y, ENNReal.ofReal |y * k y - y * k' y| =
        ENNReal.ofReal (y ^ 2 * |k y - k' y|) ^ (1/2:ℝ) *
          ENNReal.ofReal |k y - k' y| ^ (1/2:ℝ) := by
      intro y
      rw [← mul_sub, abs_mul, ofReal_sqrt_split y _ (abs_nonneg _)]
    refine (le_of_eq (lintegral_congr fun y => e2 y)).trans ?_
    exact holder_half volume (by fun_prop) (by fun_prop)
  -- bound on |a'|
  have hA' : ENNReal.ofReal |a'| ≤ (∫⁻ y, ENNReal.ofReal (y ^ 2 * k' y)) ^ (1/2:ℝ) := by
    refine (ofReal_abs_integral_le hyk').trans ?_
    have e2 : ∀ y, ENNReal.ofReal |y * k' y| =
        ENNReal.ofReal (y ^ 2 * k' y) ^ (1/2:ℝ) * ENNReal.ofReal (k' y) ^ (1/2:ℝ) := by
      intro y
      rw [abs_mul, abs_of_nonneg (hk'0 y), ofReal_sqrt_split y _ (hk'0 y)]
    refine (le_of_eq (lintegral_congr fun y => e2 y)).trans ?_
    refine (holder_half volume (by fun_prop) (by fun_prop)).trans ?_
    calc _ ≤ (∫⁻ y, ENNReal.ofReal (y ^ 2 * k' y)) ^ (1/2:ℝ) * 1 := by
          gcongr; exact ENNReal.rpow_le_one hl' (by norm_num)
      _ = _ := mul_one _
  -- bound on |p - p'|
  have hP : ENNReal.ofReal |p - p'| ≤ P ^ (1/2:ℝ) := by
    have h1 : ENNReal.ofReal |p - p'| ≤ P := by
      have e1 : p - p' = ∫ y, (k y - k' y) := (integral_sub hki hk'i).symm
      rw [e1]; exact ofReal_abs_integral_le (hki.sub hk'i)
    have h2 : ENNReal.ofReal |p - p'| ≤ 1 := by
      rw [ENNReal.ofReal_le_one, abs_le]; constructor <;> linarith
    set t := ENNReal.ofReal |p - p'|
    have ht : t = t ^ (1/2:ℝ) * t ^ (1/2:ℝ) := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num
    rw [ht]
    calc t ^ (1/2:ℝ) * t ^ (1/2:ℝ) ≤ 1 * P ^ (1/2:ℝ) := by
          gcongr
          · exact ENNReal.rpow_le_one h2 (by norm_num)
      _ = _ := one_mul _
  have hR := real_bound (a := a) (a' := a') hη hp hp'
  calc ENNReal.ofReal |a / p - a' / p'|
      ≤ ENNReal.ofReal ((1 / η) * |a - a'| + (1 / η ^ 2) * (|a'| * |p - p'|)) :=
        ENNReal.ofReal_le_ofReal hR
    _ = ENNReal.ofReal (1 / η) * ENNReal.ofReal |a - a'| +
          ENNReal.ofReal (1 / η ^ 2) * (ENNReal.ofReal |a'| * ENNReal.ofReal |p - p'|) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (abs_nonneg _)]
    _ ≤ _ := by gcongr


section Kernels

variable {X : Type*} [MeasurableSpace X]

lemma kern_meas {θ : Tuple X} (hθ : θ.WellFormed) :
    Measurable (fun p : X × ℝ => obsKernel θ.f θ.s θ.q p.1 p.2) := by
  obtain ⟨hf, ⟨hs, -⟩, -, hq, -, -⟩ := hθ
  unfold obsKernel
  exact hs.mul (hq.comp (measurable_snd.sub (hf.comp measurable_fst)))

lemma kern_nonneg {θ : Tuple X} (hθ : θ.WellFormed) (x : X) (y : ℝ) :
    0 ≤ obsKernel θ.f θ.s θ.q x y :=
  mul_nonneg (hθ.2.1.2 x y).1 (hθ.2.2.2.2.1 _)

lemma kern_le {θ : Tuple X} (hθ : θ.WellFormed) (x : X) (y : ℝ) :
    obsKernel θ.f θ.s θ.q x y ≤ θ.q (y - θ.f x) := by
  unfold obsKernel
  have h1 := hθ.2.1.2 x y
  have h2 := hθ.2.2.2.2.1 (y - θ.f x)
  nlinarith [h1.1, h1.2]

lemma q_integrable {θ : Tuple X} (hθ : θ.WellFormed) : Integrable θ.q := by
  obtain ⟨-, -, -, hq, hq0, hq1⟩ := hθ
  refine ⟨hq.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hq0)).2 ?_⟩
  rw [hq1]; exact ENNReal.one_lt_top

lemma kern_integrable {θ : Tuple X} (hθ : θ.WellFormed) (x : X) :
    Integrable (fun y => obsKernel θ.f θ.s θ.q x y) := by
  refine ((q_integrable hθ).comp_sub_right (θ.f x)).mono'
    ((kern_meas hθ).comp measurable_prodMk_left).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (kern_nonneg hθ x y)]; exact kern_le hθ x y

lemma kern_lintegral_le {θ : Tuple X} (hθ : θ.WellFormed) (x : X) :
    ∫⁻ y, ENNReal.ofReal (obsKernel θ.f θ.s θ.q x y) ≤ 1 := by
  calc ∫⁻ y, ENNReal.ofReal (obsKernel θ.f θ.s θ.q x y)
      ≤ ∫⁻ y, ENNReal.ofReal (θ.q (y - θ.f x)) :=
        lintegral_mono fun y => ENNReal.ofReal_le_ofReal (kern_le hθ x y)
    _ = ∫⁻ y, ENNReal.ofReal (θ.q y) :=
        lintegral_sub_right_eq_self (fun y => ENNReal.ofReal (θ.q y)) (θ.f x)
    _ = 1 := hθ.2.2.2.2.2

lemma meas_propensity {θ : Tuple X} (hθ : θ.WellFormed) : Measurable (propensity θ) := by
  unfold propensity
  exact ((kern_meas hθ).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

lemma meas_selectedMean {θ : Tuple X} (hθ : θ.WellFormed) : Measurable (selectedMean θ) := by
  unfold selectedMean
  have h1 : StronglyMeasurable (fun p : X × ℝ => p.2 * obsKernel θ.f θ.s θ.q p.1 p.2) :=
    (measurable_snd.mul (kern_meas hθ)).stronglyMeasurable
  exact (h1.integral_prod_right' (ν := volume)).measurable.div (meas_propensity hθ)

lemma ofReal_add_self (M : ℝ) : ENNReal.ofReal M + ENNReal.ofReal M = ENNReal.ofReal (2 * M) := by
  rcases le_or_gt 0 M with hM | hM
  · rw [← ENNReal.ofReal_add hM hM, two_mul]
  · rw [ENNReal.ofReal_of_nonpos hM.le, ENNReal.ofReal_of_nonpos (by linarith)]; simp

/-- Step 1: the observed kernels control the selected conditional means. -/
lemma step1 {θ θ' : Tuple X} (hθ : θ.WellFormed) (hθ' : θ'.WellFormed) (μ : Measure X)
    {η M : ℝ} (hη : 0 < η)
    (hov : ∀ᵐ x ∂μ, η ≤ propensity θ x) (hov' : ∀ᵐ x ∂μ, η ≤ propensity θ' x)
    (hmom : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (y ^ 2 * obsKernel θ.f θ.s θ.q x y) ∂volume ∂μ ≤
      ENNReal.ofReal M)
    (hmom' : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (y ^ 2 * obsKernel θ'.f θ'.s θ'.q x y) ∂volume ∂μ ≤
      ENNReal.ofReal M)
    (hd : discrepancy μ θ.f θ.s θ.q θ'.f θ'.s θ'.q ≠ ⊤) :
    ∫⁻ x, ENNReal.ofReal |selectedMean θ x - selectedMean θ' x| ∂μ ≤
      ENNReal.ofReal (ivC η M *
        Real.sqrt (discrepancy μ θ.f θ.s θ.q θ'.f θ'.s θ'.q).toReal) := by
  set disc := discrepancy μ θ.f θ.s θ.q θ'.f θ'.s θ'.q with hdisc
  have hkm := kern_meas hθ
  have hk'm := kern_meas hθ'
  set k := obsKernel θ.f θ.s θ.q
  set k' := obsKernel θ'.f θ'.s θ'.q
  have hB0m : Measurable fun x => ∫⁻ y, ENNReal.ofReal (y ^ 2 * k x y) :=
    Measurable.lintegral_prod_right' (f := fun p : X × ℝ => ENNReal.ofReal (p.2 ^ 2 * k p.1 p.2))
      (by fun_prop)
  have hBm : Measurable fun x => ∫⁻ y, ENNReal.ofReal (y ^ 2 * k' x y) :=
    Measurable.lintegral_prod_right' (f := fun p : X × ℝ => ENNReal.ofReal (p.2 ^ 2 * k' p.1 p.2))
      (by fun_prop)
  have hPm : Measurable fun x => ∫⁻ y, ENNReal.ofReal |k x y - k' x y| :=
    Measurable.lintegral_prod_right' (f := fun p : X × ℝ => ENNReal.ofReal |k p.1 p.2 - k' p.1 p.2|)
      (by fun_prop)
  have hYm : Measurable fun x => ∫⁻ y, ENNReal.ofReal (y ^ 2 * |k x y - k' x y|) :=
    Measurable.lintegral_prod_right'
      (f := fun p : X × ℝ => ENNReal.ofReal (p.2 ^ 2 * |k p.1 p.2 - k' p.1 p.2|)) (by fun_prop)
  have hB0fin : ∀ᵐ x ∂μ, ∫⁻ y, ENNReal.ofReal (y ^ 2 * k x y) < ⊤ :=
    ae_lt_top hB0m (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hmom)
  have hBfin : ∀ᵐ x ∂μ, ∫⁻ y, ENNReal.ofReal (y ^ 2 * k' x y) < ⊤ :=
    ae_lt_top hBm (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hmom')
  have hpt : ∀ᵐ x ∂μ, ENNReal.ofReal |selectedMean θ x - selectedMean θ' x| ≤
      ENNReal.ofReal (1 / η) * ((∫⁻ y, ENNReal.ofReal (y ^ 2 * |k x y - k' x y|)) ^ (1/2:ℝ) *
          (∫⁻ y, ENNReal.ofReal |k x y - k' x y|) ^ (1/2:ℝ)) +
        ENNReal.ofReal (1 / η ^ 2) * ((∫⁻ y, ENNReal.ofReal (y ^ 2 * k' x y)) ^ (1/2:ℝ) *
          (∫⁻ y, ENNReal.ofReal |k x y - k' x y|) ^ (1/2:ℝ)) := by
    filter_upwards [hov, hov', hB0fin, hBfin] with x h1 h2 h3 h4
    have hkx : Measurable (k x) := hkm.comp measurable_prodMk_left
    have hk'x : Measurable (k' x) := hk'm.comp measurable_prodMk_left
    exact ptwise hη (kern_nonneg hθ x) (kern_nonneg hθ' x) hkx hk'x (kern_integrable hθ x)
      (kern_integrable hθ' x)
      (integrable_y_mul (kern_nonneg hθ x) hkx (kern_integrable hθ x) h3)
      (integrable_y_mul (kern_nonneg hθ' x) hk'x (kern_integrable hθ' x) h4) h1 h2
      (kern_lintegral_le hθ x) (kern_lintegral_le hθ' x)
  -- integrated bounds
  have hYle : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (y ^ 2 * |k x y - k' x y|) ∂volume ∂μ ≤
      ENNReal.ofReal (2 * M) := by
    calc _ ≤ ∫⁻ x, ((∫⁻ y, ENNReal.ofReal (y ^ 2 * k x y)) +
          ∫⁻ y, ENNReal.ofReal (y ^ 2 * k' x y)) ∂μ := by
          refine lintegral_mono fun x => ?_
          have hkx : Measurable (k x) := hkm.comp measurable_prodMk_left
          rw [← lintegral_add_left (by fun_prop)]
          refine lintegral_mono fun y => ?_
          rw [← ENNReal.ofReal_add (by have := kern_nonneg hθ x y; positivity)
            (by have := kern_nonneg hθ' x y; positivity)]
          apply ENNReal.ofReal_le_ofReal
          have h1 := kern_nonneg hθ x y
          have h2 := kern_nonneg hθ' x y
          have hab : |k x y - k' x y| ≤ k x y + k' x y := by
            rw [abs_le]; constructor <;> linarith
          nlinarith [sq_nonneg y, mul_le_mul_of_nonneg_left hab (sq_nonneg y)]
      _ = (∫⁻ x, ∫⁻ y, ENNReal.ofReal (y ^ 2 * k x y) ∂volume ∂μ) +
          ∫⁻ x, ∫⁻ y, ENNReal.ofReal (y ^ 2 * k' x y) ∂volume ∂μ := lintegral_add_left hB0m _
      _ ≤ ENNReal.ofReal M + ENNReal.ofReal M := add_le_add hmom hmom'
      _ = _ := ofReal_add_self M
  have hPint : ∫⁻ x, ∫⁻ y, ENNReal.ofReal |k x y - k' x y| ∂volume ∂μ = disc := rfl
  set δ := disc.toReal
  have hdδ : disc = ENNReal.ofReal δ := (ENNReal.ofReal_toReal hd).symm
  calc ∫⁻ x, ENNReal.ofReal |selectedMean θ x - selectedMean θ' x| ∂μ
      ≤ ∫⁻ x, (ENNReal.ofReal (1 / η) * ((∫⁻ y, ENNReal.ofReal (y ^ 2 * |k x y - k' x y|)) ^ (1/2:ℝ) *
          (∫⁻ y, ENNReal.ofReal |k x y - k' x y|) ^ (1/2:ℝ)) +
        ENNReal.ofReal (1 / η ^ 2) * ((∫⁻ y, ENNReal.ofReal (y ^ 2 * k' x y)) ^ (1/2:ℝ) *
          (∫⁻ y, ENNReal.ofReal |k x y - k' x y|) ^ (1/2:ℝ))) ∂μ := lintegral_mono_ae hpt
    _ = ENNReal.ofReal (1 / η) * ∫⁻ x, ((∫⁻ y, ENNReal.ofReal (y ^ 2 * |k x y - k' x y|)) ^ (1/2:ℝ) *
          (∫⁻ y, ENNReal.ofReal |k x y - k' x y|) ^ (1/2:ℝ)) ∂μ +
        ENNReal.ofReal (1 / η ^ 2) * ∫⁻ x, ((∫⁻ y, ENNReal.ofReal (y ^ 2 * k' x y)) ^ (1/2:ℝ) *
          (∫⁻ y, ENNReal.ofReal |k x y - k' x y|) ^ (1/2:ℝ)) ∂μ := by
        rw [lintegral_add_left (by fun_prop), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (1 / η) * ((ENNReal.ofReal (2 * M)) ^ (1/2:ℝ) * disc ^ (1/2:ℝ)) +
        ENNReal.ofReal (1 / η ^ 2) * ((ENNReal.ofReal M) ^ (1/2:ℝ) * disc ^ (1/2:ℝ)) := by
        gcongr
        · refine (holder_half μ hYm.aemeasurable hPm.aemeasurable).trans ?_
          rw [hPint]; gcongr
        · refine (holder_half μ hBm.aemeasurable hPm.aemeasurable).trans ?_
          rw [hPint]; gcongr
    _ = ENNReal.ofReal (ivC η M * Real.sqrt δ) := by
        rw [hdδ, ofReal_rpow_half, ofReal_rpow_half, ofReal_rpow_half,
          ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        unfold ivC; ring

end Kernels

/-- Step 2: the index restriction converts regressor separation into mean separation. -/
lemma step2 {d : ℕ} {θ θ' : Tuple (Rd d)} (hθ : θ.WellFormed) (hθ' : θ'.WellFormed)
    [IsProbabilityMeasure θ.D] {η M ρ civ : ℝ} (hρ : 0 < ρ) (hc : 0 < civ)
    (w w' : Rd d) (hf : ∀ x, θ.f x = inner ℝ w x) (hf' : ∀ x, θ'.f x = inner ℝ w' x)
    (h3 : IVAssumption3 η M ρ civ θ θ') :
    ENNReal.ofReal (civ * ‖w - w'‖ * Real.sqrt ρ) ≤
      2 * ∫⁻ x, ENNReal.ofReal |selectedMean θ x - selectedMean θ' x| ∂θ.D := by
  set Pp := propPair θ θ' with hPpdef
  have hPm : Measurable Pp := (meas_propensity hθ).prodMk (meas_propensity hθ')
  set G := fun x => selectedMean θ x - selectedMean θ' x with hGdef
  have hGm : Measurable G := (meas_selectedMean hθ).sub (meas_selectedMean hθ')
  have hGm' : Measurable fun x => ENNReal.ofReal |G x| := by fun_prop
  obtain ⟨lam, lam', hi1, hi2⟩ := h3.index
  set N := toMeasurable θ.D {x | ¬ (selectedMean θ x = θ.f x + lam (propensity θ x) ∧
    selectedMean θ' x = θ'.f x + lam' (propensity θ' x))} with hNdef
  have hN0 : θ.D N = 0 := by
    rw [hNdef, measure_toMeasurable]; exact ae_iff.1 (hi1.and hi2)
  set ν := θ.D.map Pp
  have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hPm.aemeasurable
  have : IsMarkovKernel (ivCondLaw θ θ') := by unfold ivCondLaw; infer_instance
  set κ := ivCondLaw θ θ'
  have hcomp : ν ⊗ₘ κ = θ.D.map (fun x => (Pp x, id x)) :=
    compProd_map_condDistrib aemeasurable_id
  have hgood : ∀ᵐ z ∂(ν ⊗ₘ κ), Pp z.2 = z.1 ∧ z.2 ∉ N := by
    rw [hcomp, ae_map_iff (hPm.prodMk measurable_id).aemeasurable]
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with x hx using ⟨rfl, hx⟩
    · exact (measurableSet_eq_fun (hPm.comp measurable_snd) measurable_fst).inter
        (measurable_snd (measurableSet_toMeasurable _ _).compl)
  have hcell := Measure.ae_ae_of_ae_compProd hgood
  set a := w - w'
  have hlow : ∀ᵐ uv ∂ν, ENNReal.ofReal (civ * ‖a‖ * Real.sqrt ρ) ≤
      2 * ∫⁻ x, ENNReal.ofReal |G x| ∂(κ uv) := by
    filter_upwards [hcell, h3.rank, h3.anticoncentration a] with uv hc' hr ha
    have hGx : ∀ᵐ x ∂(κ uv), G x = inner ℝ a x + (lam uv.1 - lam' uv.2) := by
      filter_upwards [hc'] with x hx
      obtain ⟨hx1, hx2⟩ := hx
      have hI : selectedMean θ x = θ.f x + lam (propensity θ x) ∧
          selectedMean θ' x = θ'.f x + lam' (propensity θ' x) := by
        by_contra h; exact hx2 (subset_toMeasurable _ _ h)
      have e1 : propensity θ x = uv.1 := by rw [← hx1]; rfl
      have e2 : propensity θ' x = uv.2 := by rw [← hx1]; rfl
      simp only [hGdef, hI.1, hI.2, hf, hf', e1, e2, a, inner_sub_left]
      ring
    have hpair : ∫⁻ x₁, ∫⁻ x₂, ENNReal.ofReal |inner ℝ a (x₁ - x₂)| ∂(κ uv) ∂(κ uv) ≤
        2 * ∫⁻ x, ENNReal.ofReal |G x| ∂(κ uv) := by
      calc _ ≤ ∫⁻ x₁, ∫⁻ x₂, (ENNReal.ofReal |G x₁| + ENNReal.ofReal |G x₂|) ∂(κ uv) ∂(κ uv) := by
            apply lintegral_mono_ae
            filter_upwards [hGx] with x₁ h1
            apply lintegral_mono_ae
            filter_upwards [hGx] with x₂ h2
            rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
            apply ENNReal.ofReal_le_ofReal
            have : inner ℝ a (x₁ - x₂) = G x₁ - G x₂ := by
              rw [inner_sub_right, h1, h2]; ring
            rw [this]; exact abs_sub _ _
        _ = ∫⁻ x₁, (ENNReal.ofReal |G x₁| + ∫⁻ x, ENNReal.ofReal |G x| ∂(κ uv)) ∂(κ uv) := by
            refine lintegral_congr fun x₁ => ?_
            rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
        _ = 2 * ∫⁻ x, ENNReal.ofReal |G x| ∂(κ uv) := by
            rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
              two_mul]
    calc ENNReal.ofReal (civ * ‖a‖ * Real.sqrt ρ)
        ≤ ENNReal.ofReal (civ * ‖a‖ * Real.sqrt (lamMin (covMatrix (ivCondLaw θ θ' uv)))) :=
          ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hr.2) (by positivity))
      _ ≤ _ := ha
      _ ≤ _ := hpair
  calc ENNReal.ofReal (civ * ‖a‖ * Real.sqrt ρ)
      = ∫⁻ uv, ENNReal.ofReal (civ * ‖a‖ * Real.sqrt ρ) ∂ν := by
        rw [lintegral_const, measure_univ, mul_one]
    _ ≤ ∫⁻ uv, 2 * ∫⁻ x, ENNReal.ofReal |G x| ∂(κ uv) ∂ν := lintegral_mono_ae hlow
    _ = 2 * ∫⁻ uv, ∫⁻ x, ENNReal.ofReal |G x| ∂(κ uv) ∂ν :=
        lintegral_const_mul' _ _ (by norm_num)
    _ = 2 * ∫⁻ z, ENNReal.ofReal |G z.2| ∂(ν ⊗ₘ κ) := by
        congr 1
        exact (Measure.lintegral_compProd (f := fun z : (ℝ × ℝ) × Rd d => ENNReal.ofReal |G z.2|)
          (hGm'.comp measurable_snd)).symm
    _ = 2 * ∫⁻ x, ENNReal.ofReal |G x| ∂θ.D := by
        rw [hcomp]
        congr 1
        exact lintegral_map (f := fun z : (ℝ × ℝ) × Rd d => ENNReal.ofReal |G z.2|)
          (hGm'.comp measurable_snd) (hPm.prodMk measurable_id)

lemma real_final {civ ρ ε L n C δ : ℝ} (hc : 0 < civ) (hρ : 0 < ρ) (hε : 0 ≤ ε) (hL : 0 ≤ L)
    (hn : 0 ≤ n) (hC : 0 ≤ C) (hδ : 0 ≤ δ) (h1 : ε ≤ n * L)
    (h2 : civ * n * Real.sqrt ρ ≤ 2 * C * Real.sqrt δ) :
    civ ^ 2 * ρ * ε ^ 2 / (4 * L ^ 2 * C ^ 2) ≤ δ := by
  have hs : 0 ≤ Real.sqrt ρ := Real.sqrt_nonneg _
  have h3 : civ * Real.sqrt ρ * ε ≤ 2 * L * C * Real.sqrt δ := by
    calc civ * Real.sqrt ρ * ε ≤ civ * Real.sqrt ρ * (n * L) := by gcongr
      _ = L * (civ * n * Real.sqrt ρ) := by ring
      _ ≤ L * (2 * C * Real.sqrt δ) := by gcongr
      _ = _ := by ring
  have h4 : (civ * Real.sqrt ρ * ε) ^ 2 ≤ (2 * L * C * Real.sqrt δ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h3 2
  have e1 : (civ * Real.sqrt ρ * ε) ^ 2 = civ ^ 2 * ρ * ε ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hρ.le]
  have e2 : (2 * L * C * Real.sqrt δ) ^ 2 = 4 * L ^ 2 * C ^ 2 * δ := by
    rw [mul_pow, Real.sq_sqrt hδ]; ring
  rw [e1, e2] at h4
  rcases eq_or_lt_of_le (show 0 ≤ 4 * L ^ 2 * C ^ 2 by positivity) with h0 | h0
  · rw [← h0, div_zero]; exact hδ
  · rw [div_le_iff₀ h0]; linarith

end SelectionBiasReg.IVProofA

open SelectionBiasReg SelectionBiasReg.IVProofA in
theorem solution {d : ℕ} (S : Set (Rd d → ℝ → ℝ)) (DIV : Set (Measure (Rd d)))
    (Q : Set (ℝ → ℝ)) (Θ : Set (Tuple (Rd d))) (hΘ : Θ ⊆ cartesian (linF d) S DIV Q)
    (hwf : ∀ θ ∈ Θ, θ.WellFormed) (hprob : ∀ μ ∈ DIV, IsProbabilityMeasure μ)
    (η M ρ civ : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (hρ : 0 < ρ) (hc : 0 < civ)
    (hA3 : ∀ θ ∈ Θ, ∀ θ' ∈ Θ, ∀ _ : IsFiniteMeasure θ.D, IVAssumption3 η M ρ civ θ θ')
    (hL : ivL DIV ≠ ⊤) :
    Condition2 Θ (ivRate civ ρ (ivL DIV).toReal η M) := by
  refine ⟨fun ε hε => ?_, fun θ hθ θ' hθ' ε hε hsep => ?_⟩
  · unfold ivRate
    apply div_nonneg
    · have := sq_nonneg civ; have := sq_nonneg ε; positivity
    · positivity
  have hw := hwf θ hθ
  have hw' := hwf θ' hθ'
  haveI : IsProbabilityMeasure θ.D := hw.2.2.1
  have h3 := hA3 θ hθ θ' hθ' inferInstance
  obtain ⟨w, hfw⟩ := (hΘ hθ).1
  obtain ⟨w', hfw'⟩ := (hΘ hθ').1
  set L := (ivL DIV).toReal with hLdef
  -- (a) separation controls the coefficient gap
  have hεL : ε ≤ ‖w - w'‖ * L := by
    have h1 : l1Sep θ.D θ.f θ'.f ≤ ENNReal.ofReal ‖w - w'‖ * ivL DIV := by
      calc l1Sep θ.D θ.f θ'.f ≤ ∫⁻ x, ENNReal.ofReal ‖w - w'‖ * ENNReal.ofReal ‖x‖ ∂θ.D := by
            unfold l1Sep
            refine lintegral_mono fun x => ?_
            rw [← ENNReal.ofReal_mul (norm_nonneg _), hfw, hfw', ← inner_sub_left]
            exact ENNReal.ofReal_le_ofReal (abs_real_inner_le_norm _ _)
        _ = ENNReal.ofReal ‖w - w'‖ * ∫⁻ x, ENNReal.ofReal ‖x‖ ∂θ.D :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ _ := by
            gcongr
            exact le_iSup₂ (f := fun μ (_ : μ ∈ DIV) => ∫⁻ x, ENNReal.ofReal ‖x‖ ∂μ) θ.D
              (hΘ hθ).2.2.1
    have h2 := hsep.trans h1
    rw [← ENNReal.ofReal_toReal hL, ← ENNReal.ofReal_mul (norm_nonneg _)] at h2
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2
  refine le_add_left ?_
  set disc := discrepancy θ.D θ.f θ.s θ.q θ'.f θ'.s θ'.q
  by_cases hd : disc = ⊤
  · rw [hd]; exact le_top
  rw [← ENNReal.ofReal_toReal hd]
  apply ENNReal.ofReal_le_ofReal
  have hS1 := step1 hw hw' θ.D hη h3.overlap.1 h3.overlap.2 h3.moment.1 h3.moment.2 hd
  have hS2 := step2 hw hw' hρ hc w w' hfw hfw' h3
  have hC : 0 ≤ ivC η M := by unfold ivC; positivity
  have hcomb : ENNReal.ofReal (civ * ‖w - w'‖ * Real.sqrt ρ) ≤
      ENNReal.ofReal (2 * (ivC η M * Real.sqrt disc.toReal)) := by
    refine hS2.trans ?_
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    gcongr
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hcomb
  exact real_final hc hρ hε ENNReal.toReal_nonneg (norm_nonneg _) hC ENNReal.toReal_nonneg hεL
    (by linarith)
