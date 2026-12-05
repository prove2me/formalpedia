-- Prove2me | Definitions.hex_16.hex_71.Def_Helfgott_EtaSqLogCore
-- name    : Helfgott_EtaSqLogCore
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-05T11:49:43.343429+00:00
-- url     : https://prove2.me/theorems/1671b325-1612-52d5-ae9c-233ba439aa6c
-- title:
--   Eta-plus squared log integral external core
-- statement:
--   Mechanical import of an external Lean 4 formalization; see source.
-- source:
--   calr3/ternary-goldbach, EtaPlusSqLog.lean dependency closure

import Mathlib
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.Analysis.Fourier.LpSpace

/- ===== TernaryGoldbach/Prelim/PlancherelReal.lean ===== -/

/-!
# Plancherel for `L¹ ∩ L²` functions on `ℝ`

Mathlib has the `L²` Fourier transform (`MeasureTheory.Lp.fourierTransformₗᵢ`, `Lp.norm_fourier_eq`). For
`f ∈ L¹ ∩ L²` we identify it a.e. with the integral `𝓕 f`: both define the same tempered distribution
(`Lp.fourier_toTemperedDistribution_eq` and `VectorFourier.integral_fourierIntegral_smul_eq_flip`), and
`ae_eq_zero_of_integral_contDiff_smul_eq_zero` concludes. Hence `∫ |𝓕 f|² = ∫ |f|²`.
-/

open MeasureTheory FourierTransform


open MeasureTheory

theorem integral_comp_exp_book {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) :
    (∫ x : ℝ, Real.exp x • g (Real.exp x)) = ∫ y in Set.Ioi (0 : ℝ), g y := by
  symm
  rw [← Real.range_exp, ← Set.image_univ]
  simpa using integral_image_eq_integral_abs_deriv_smul (s := (Set.univ : Set ℝ))
    (by simp) (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn g

theorem integrable_comp_exp_book {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) :
    Integrable (fun x : ℝ => Real.exp x • g (Real.exp x)) ↔
      IntegrableOn g (Set.Ioi (0 : ℝ)) := by
  rw [← integrableOn_univ, ← Real.range_exp, ← Set.image_univ]
  symm
  simpa using integrableOn_image_iff_integrableOn_abs_deriv_smul (s := (Set.univ : Set ℝ))
    (by simp) (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn g

open scoped ContDiff SchwartzMap

namespace TernaryGoldbach

theorem innerₗ_real_flip : (innerₗ ℝ : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ).flip = innerₗ ℝ := by
  ext; simp

/-- For `f ∈ L¹ ∩ L²`, the `L²` Fourier transform of `f` is the integral `𝓕 f` a.e. -/
theorem fourierL2_ae_eq {f : ℝ → ℂ} (h1 : Integrable f) (h2 : MemLp f 2) :
    ((𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume] 𝓕 f := by
  set F : Lp ℂ 2 (volume : Measure ℝ) := h2.toLp f with hF
  set G : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 F with hG
  have hFf : (F : ℝ → ℂ) =ᵐ[volume] f := h2.coeFn_toLp
  have hcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by fun_prop) h1
  have hloc : LocallyIntegrable (fun x => (G : ℝ → ℂ) x - 𝓕 f x) volume :=
    ((Lp.memLp G).locallyIntegrable (by norm_num)).sub hcont.locallyIntegrable
  have key : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      ∫ x, g x • ((G : ℝ → ℂ) x - 𝓕 f x) = 0 := by
    intro g hg hgc
    have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
    have hg₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
    set g' := hg₁.toSchwartzMap hg₂ with hg'
    have hg'g : ∀ x, g' x = (g x : ℂ) := fun x => rfl
    -- `∫ g G = ∫ (𝓕 g') f`
    have e1 : ∫ x, g' x • (G : ℝ → ℂ) x = ∫ x, (𝓕 g') x • f x := by
      have h := congrArg (fun T : 𝓢'(ℝ, ℂ) => T g') (Lp.fourier_toTemperedDistribution_eq F)
      simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at h
      rw [← h]
      exact MeasureTheory.integral_congr_ae (hFf.mono fun x hx => by simp only; rw [hx])
    -- `∫ (𝓕 g') f = ∫ g' (𝓕 f)`
    have e2 : ∫ x, (𝓕 g') x • f x = ∫ x, g' x • 𝓕 f x := by
      have := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := volume) (ν := volume)
        (L := innerₗ ℝ) (e := 𝐞) (f := (g' : ℝ → ℂ)) (g := f) Real.continuous_fourierChar
        (by fun_prop) (g'.integrable) h1
      rw [innerₗ_real_flip] at this
      exact this
    have hIG : Integrable (fun x => g' x • (G : ℝ → ℂ) x) := by
      simp only [smul_eq_mul]
      exact (g'.memLp 2 volume).integrable_mul (Lp.memLp G)
    have hIF : Integrable (fun x => g' x • 𝓕 f x) := by
      refine Integrable.mono' (g'.integrable.norm.mul_const (∫ x, ‖f x‖))
        ((g'.continuous.smul hcont).aestronglyMeasurable) (Filter.Eventually.of_forall fun x => ?_)
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume (innerₗ ℝ) f x) (norm_nonneg _)
    have e3 : ∫ x, g x • ((G : ℝ → ℂ) x - 𝓕 f x) =
        (∫ x, g' x • (G : ℝ → ℂ) x) - ∫ x, g' x • 𝓕 f x := by
      have hfun : (fun x => g x • ((G : ℝ → ℂ) x - 𝓕 f x)) =
          fun x => g' x • (G : ℝ → ℂ) x - g' x • 𝓕 f x := by
        funext x; rw [hg'g, smul_sub, Complex.real_smul, Complex.real_smul]; rfl
      rw [hfun]; exact integral_sub hIG hIF
    rw [e3]
    exact sub_eq_zero.2 (e1.trans e2)
  have := ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc key
  exact this.mono fun x hx => sub_eq_zero.1 hx

theorem L2_norm_sq_eq (H : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖H‖ ^ 2 = ∫ x, ‖(H : ℝ → ℂ) x‖ ^ 2 := by
  have h := L2.inner_def (𝕜 := ℂ) H H
  rw [inner_self_eq_norm_sq_to_K] at h
  simp_rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at h
  have h' : ((∫ x, ‖(H : ℝ → ℂ) x‖ ^ 2 : ℝ) : ℂ) = ∫ x, ((‖(H : ℝ → ℂ) x‖ : ℂ)) ^ 2 := by
    rw [← integral_complex_ofReal]; push_cast; rfl
  have h'' : ((‖H‖ ^ 2 : ℝ) : ℂ) = ((∫ x, ‖(H : ℝ → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; exact h.trans h'.symm
  exact_mod_cast h''

/-- **Plancherel for `L¹ ∩ L²` on `ℝ`**: `∫ |𝓕 f|² = ∫ |f|²`. -/
theorem integral_norm_sq_fourier {f : ℝ → ℂ} (h1 : Integrable f) (h2 : MemLp f 2) :
    ∫ ξ, ‖𝓕 f ξ‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  set F : Lp ℂ 2 (volume : Measure ℝ) := h2.toLp f with hF
  have hG := fourierL2_ae_eq h1 h2
  have hFf : (F : ℝ → ℂ) =ᵐ[volume] f := h2.coeFn_toLp
  calc ∫ ξ, ‖𝓕 f ξ‖ ^ 2 = ∫ ξ, ‖((𝓕 F : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖ ^ 2 :=
        MeasureTheory.integral_congr_ae (hG.mono fun ξ h => by simp only; rw [h])
    _ = ‖(𝓕 F : Lp ℂ 2 (volume : Measure ℝ))‖ ^ 2 := (L2_norm_sq_eq _).symm
    _ = ‖F‖ ^ 2 := by rw [Lp.norm_fourier_eq]
    _ = ∫ x, ‖(F : ℝ → ℂ) x‖ ^ 2 := L2_norm_sq_eq _
    _ = ∫ x, ‖f x‖ ^ 2 := MeasureTheory.integral_congr_ae (hFf.mono fun x h => by simp only; rw [h])

/-- `𝓕 f ∈ L²` for `f ∈ L¹ ∩ L²`. -/
theorem memLp_fourier {f : ℝ → ℂ} (h1 : Integrable f) (h2 : MemLp f 2) : MemLp (𝓕 f) 2 :=
  (Lp.memLp (𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure ℝ))).ae_eq (fourierL2_ae_eq h1 h2)

end TernaryGoldbach


/- ===== TernaryGoldbach/MajorArcs/EtaCirc.lean ===== -/

/-!
# The approximation `η◦` and the tail of its Fourier transform

`η◦(t) = h(t) t e^{-t²/2} = t³(2 - t)³ e^{t - 1/2 - t²/2}` on `[0, 2]` ([H, (11.3)]), i.e.
`(t(2 - t))³ e^{-(t-1)²/2}`. It is `C²` with `η◦ = η◦' = 0` at `0` and `2`, so two integrations by
parts give `η̂◦(ξ) = (2πiξ)⁻² (η◦''·1_{[0,2]})^(ξ)`, and Plancherel with `|η◦''| ≤ 7` gives
`∫_{|ξ| ≥ T} |η̂◦(ξ)|² dξ ≤ 98/(2πT)⁴`.
-/

open Real MeasureTheory FourierTransform Set
open Complex (I)

namespace TernaryGoldbach.MajorArcs

/-- `η◦` on `[0, 2]`: `(t(2 - t))³ e^{-(t-1)²/2}`. -/
noncomputable def P0 (t : ℝ) : ℝ := (t * (2 - t)) ^ 3 * Real.exp (-(t - 1) ^ 2 / 2)

/-- `P0'`. -/
noncomputable def P1 (t : ℝ) : ℝ :=
  -(t - 1) * (t * (2 - t)) ^ 2 * (7 - (t - 1) ^ 2) * Real.exp (-(t - 1) ^ 2 / 2)

/-- `P0'' = Q₂((t-1)²) e^{-(t-1)²/2}`. -/
noncomputable def Q2 (v : ℝ) : ℝ := -7 + 52 * v - 60 * v ^ 2 + 16 * v ^ 3 - v ^ 4

noncomputable def P2 (t : ℝ) : ℝ := Q2 ((t - 1) ^ 2) * Real.exp (-(t - 1) ^ 2 / 2)

/-- **`η◦`** ([H, (11.3)]): `t³(2 - t)³ e^{t - 1/2 - t²/2}` on `[0, 2]`, `0` elsewhere. -/
noncomputable def etaO (t : ℝ) : ℝ := (Icc (0 : ℝ) 2).indicator P0 t

theorem hasDerivAt_gauss1 (t : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-(t - 1) ^ 2 / 2))
      (Real.exp (-(t - 1) ^ 2 / 2) * (-(t - 1))) t := by
  have h1 : HasDerivAt (fun t : ℝ => -(t - 1) ^ 2 / 2) (-(t - 1)) t :=
    ((((hasDerivAt_id' t).sub_const 1).pow 2).neg.div_const 2).congr_deriv (by push_cast; ring)
  exact h1.exp

theorem hasDerivAt_P0 (t : ℝ) : HasDerivAt P0 (P1 t) t := by
  have h1 : HasDerivAt (fun t : ℝ => (t * (2 - t)) ^ 3) (3 * (t * (2 - t)) ^ 2 * (2 - 2 * t)) t :=
    (((hasDerivAt_id' t).mul ((hasDerivAt_const t (2:ℝ)).sub (hasDerivAt_id' t))).pow 3).congr_deriv
      (by simp only [Pi.mul_apply, Pi.sub_apply]; push_cast; ring)
  unfold P0 P1
  exact (h1.mul (hasDerivAt_gauss1 t)).congr_deriv (by ring)

theorem hasDerivAt_P1 (t : ℝ) : HasDerivAt P1 (P2 t) t := by
  have a := ((hasDerivAt_id' t).sub_const 1).neg
  have b := ((hasDerivAt_id' t).mul ((hasDerivAt_const t (2:ℝ)).sub (hasDerivAt_id' t))).pow 2
  have c := (hasDerivAt_const t (7:ℝ)).sub (((hasDerivAt_id' t).sub_const 1).pow 2)
  unfold P1 P2 Q2
  exact (((a.mul b).mul c).mul (hasDerivAt_gauss1 t)).congr_deriv
    (by simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, Pi.neg_apply]; push_cast; ring)

theorem continuous_P0 : Continuous P0 := by unfold P0; fun_prop
theorem continuous_P1 : Continuous P1 := by unfold P1; fun_prop
theorem continuous_P2 : Continuous P2 := by unfold P2 Q2; fun_prop

theorem P0_zero : P0 0 = 0 := by simp [P0]
theorem P0_two : P0 2 = 0 := by simp [P0]
theorem P1_zero : P1 0 = 0 := by simp [P1]
theorem P1_two : P1 2 = 0 := by simp [P1]

theorem abs_Q2_le {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) : |Q2 v| ≤ 7 := by
  unfold Q2
  rw [abs_le]; constructor
  · nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 h1),
      mul_nonneg (mul_nonneg (mul_nonneg h0 h0) h0) (sub_nonneg.2 h1)]
  · nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 h1),
      sq_nonneg (v - 0.55), mul_nonneg (sq_nonneg (v - 0.55)) h0,
      mul_nonneg (sq_nonneg (v - 0.55)) (sub_nonneg.2 h1)]

theorem abs_P2_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) : |P2 t| ≤ 7 := by
  obtain ⟨h0, h2⟩ := ht
  have hv0 : 0 ≤ (t - 1) ^ 2 := sq_nonneg _
  have hv1 : (t - 1) ^ 2 ≤ 1 := by nlinarith
  unfold P2
  rw [abs_mul, Real.abs_exp]
  have he : Real.exp (-(t - 1) ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  calc |Q2 ((t - 1) ^ 2)| * Real.exp (-(t - 1) ^ 2 / 2) ≤ 7 * 1 :=
        mul_le_mul (abs_Q2_le hv0 hv1) he (Real.exp_pos _).le (by norm_num)
    _ = 7 := by ring

/-! ## Integration by parts against `e(-ξt)` -/

theorem hasDerivAt_cexp_fourier (ξ t : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (↑(-2 * π * t * ξ) * I))
      (Complex.exp (↑(-2 * π * t * ξ) * I) * (↑(-2 * π * ξ) * I)) t := by
  have h : HasDerivAt (fun t : ℝ => (↑(-2 * π * t * ξ) : ℂ) * I) (↑(-2 * π * ξ) * I) t := by
    exact ((((hasDerivAt_id' t).const_mul (-2 * π)).mul_const ξ).ofReal_comp.mul_const I).congr_deriv
      (by push_cast; ring)
  exact h.cexp

/-- One integration by parts against `e(-ξt)` on `[a, b]` when `f(a) = f(b) = 0`. -/
theorem ibp_fourier {f f' : ℝ → ℝ} {a b ξ : ℝ} (hξ : ξ ≠ 0) (hf : ∀ t, HasDerivAt f (f' t) t)
    (hf' : Continuous f') (ha : f a = 0) (hb : f b = 0) :
    ∫ t in a..b, Complex.exp (↑(-2 * π * t * ξ) * I) * (f t : ℂ) =
      (1 / (2 * π * ξ * I)) * ∫ t in a..b, Complex.exp (↑(-2 * π * t * ξ) * I) * (f' t : ℂ) := by
  set c : ℂ := ↑(-2 * π * ξ) * I with hc
  have hc0 : c ≠ 0 := by
    rw [hc]
    refine mul_ne_zero (Complex.ofReal_ne_zero.2 ?_) Complex.I_ne_zero
    exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hξ
  have hv (t : ℝ) :
      HasDerivAt (fun x : ℝ => Complex.exp (↑(-2 * π * x * ξ) * I) / c)
        (Complex.exp (↑(-2 * π * t * ξ) * I)) t := by
    apply ((hasDerivAt_cexp_fourier ξ t).div_const c).congr_deriv
    rw [← hc, mul_div_cancel_right₀ _ hc0]
  have he : Continuous (fun t : ℝ => Complex.exp (↑(-2 * π * t * ξ) * I)) := by
    fun_prop
  let u : ℝ → ℂ := fun t => (f t : ℂ)
  let du : ℝ → ℂ := fun t => (f' t : ℂ)
  let e : ℝ → ℂ := fun t => Complex.exp (↑(-2 * π * t * ξ) * I)
  let v : ℝ → ℂ := fun t => e t / c
  have hu' (t : ℝ) : HasDerivAt u (du t) t := (hf t).ofReal_comp
  have hv' (t : ℝ) : HasDerivAt v (e t) t := hv t
  have hiu : IntervalIntegrable du volume a b :=
    (Complex.continuous_ofReal.comp hf').intervalIntegrable a b
  have hiv : IntervalIntegrable e volume a b := he.intervalIntegrable a b
  have key := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := u) (u' := du) (v := v) (v' := e)
    (fun t _ => hu' t) (fun t _ => hv' t) hiu hiv
  dsimp only [u, du, v, e] at key
  simp only [ha, hb, Complex.ofReal_zero, zero_mul, sub_zero, zero_sub] at key
  calc ∫ t in a..b, Complex.exp (↑(-2 * π * t * ξ) * I) * (f t : ℂ)
      = ∫ t in a..b, (f t : ℂ) * Complex.exp (↑(-2 * π * t * ξ) * I) := by
        congr 1; ext t; exact mul_comm _ _
    _ = -∫ t in a..b, (f' t : ℂ) * (Complex.exp (↑(-2 * π * t * ξ) * I) / c) := key
    _ = -((1 / c) * ∫ t in a..b, Complex.exp (↑(-2 * π * t * ξ) * I) * (f' t : ℂ)) := by
        rw [← intervalIntegral.integral_const_mul]
        congr 2
        funext t
        simp only [div_eq_mul_inv]
        ac_rfl
    _ = (1 / (2 * π * ξ * I)) * ∫ t in a..b, Complex.exp (↑(-2 * π * t * ξ) * I) * (f' t : ℂ) := by
        have hcneg : c = -(2 * (π : ℂ) * ξ * I) := by rw [hc]; push_cast; ring
        rw [hcneg, div_neg, neg_mul, neg_neg]


/-! ## The Fourier transform of `η◦` -/

/-- `η̂` of a function supported on `[0, 2]` as an interval integral. -/
theorem fourier_indicator_Icc {f : ℝ → ℝ} (ξ : ℝ) :
    𝓕 (fun t => (((Icc (0 : ℝ) 2).indicator f t : ℝ) : ℂ)) ξ =
      ∫ t in (0 : ℝ)..2, Complex.exp (↑(-2 * π * t * ξ) * I) * (f t : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul, intervalIntegral.integral_of_le (by norm_num),
    ← integral_Icc_eq_integral_Ioc, ← MeasureTheory.integral_indicator measurableSet_Icc]
  congr 1; ext t
  by_cases ht : t ∈ Icc (0 : ℝ) 2
  · simp [indicator_of_mem ht, smul_eq_mul, mul_comm]
  · simp [indicator_of_notMem ht]

/-- **Two integrations by parts**: `η̂◦(ξ) = -(2πξ)⁻² (η◦''·1_{[0,2]})^(ξ)`. -/
theorem fourier_etaO_eq {ξ : ℝ} (hξ : ξ ≠ 0) :
    𝓕 (fun t => (etaO t : ℂ)) ξ =
      (1 / (2 * π * ξ * I)) ^ 2 * 𝓕 (fun t => (((Icc (0 : ℝ) 2).indicator P2 t : ℝ) : ℂ)) ξ := by
  unfold etaO
  rw [fourier_indicator_Icc, fourier_indicator_Icc,
    ibp_fourier hξ hasDerivAt_P0 continuous_P1 P0_zero P0_two,
    ibp_fourier hξ hasDerivAt_P1 continuous_P2 P1_zero P1_two]
  ring

theorem norm_fourier_etaO_eq {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖𝓕 (fun t => (etaO t : ℂ)) ξ‖ =
      ‖𝓕 (fun t => (((Icc (0 : ℝ) 2).indicator P2 t : ℝ) : ℂ)) ξ‖ / (2 * π * |ξ|) ^ 2 := by
  rw [fourier_etaO_eq hξ, norm_mul, norm_pow, norm_div, norm_one]
  have : ‖(2 * π * ξ * I : ℂ)‖ = 2 * π * |ξ| := by
    rw [norm_mul, Complex.norm_I, mul_one]
    have : (2 * π * ξ : ℂ) = ((2 * π * ξ : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos Real.pi_pos]
    norm_num
  rw [this]; field_simp

theorem integrable_indicator_P2 :
    Integrable (fun t => (((Icc (0 : ℝ) 2).indicator P2 t : ℝ) : ℂ)) := by
  have : (fun t => (((Icc (0 : ℝ) 2).indicator P2 t : ℝ) : ℂ)) =
      (Icc (0 : ℝ) 2).indicator (fun t => (P2 t : ℂ)) := by
    ext t; by_cases ht : t ∈ Icc (0 : ℝ) 2 <;> simp [ht]
  rw [this, integrable_indicator_iff measurableSet_Icc]
  exact (Complex.continuous_ofReal.comp continuous_P2).integrableOn_Icc

theorem memLp_indicator_P2 :
    MemLp (fun t => (((Icc (0 : ℝ) 2).indicator P2 t : ℝ) : ℂ)) 2 := by
  have : (fun t => (((Icc (0 : ℝ) 2).indicator P2 t : ℝ) : ℂ)) =
      (Icc (0 : ℝ) 2).indicator (fun t => (P2 t : ℂ)) := by
    ext t; by_cases ht : t ∈ Icc (0 : ℝ) 2 <;> simp [ht]
  rw [this, memLp_indicator_iff_restrict (μ := volume) measurableSet_Icc]
  have hc : Continuous fun t => (P2 t : ℂ) := Complex.continuous_ofReal.comp continuous_P2
  refine MemLp.of_bound (μ := volume.restrict (Icc (0 : ℝ) 2)) hc.aestronglyMeasurable 7 ?_
  refine (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun t ht => ?_)
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact abs_P2_le ht

theorem integral_norm_sq_indicator_P2_le :
    ∫ t, ‖(((Icc (0 : ℝ) 2).indicator P2 t : ℝ) : ℂ)‖ ^ 2 ≤ 98 := by
  have : (fun t => ‖(((Icc (0 : ℝ) 2).indicator P2 t : ℝ) : ℂ)‖ ^ 2) =
      (Icc (0 : ℝ) 2).indicator (fun t => P2 t ^ 2) := by
    ext t; by_cases ht : t ∈ Icc (0 : ℝ) 2 <;> simp [ht, Complex.norm_real]
  rw [this, MeasureTheory.integral_indicator measurableSet_Icc]
  calc ∫ t in Icc (0 : ℝ) 2, P2 t ^ 2 ≤ ∫ t in Icc (0 : ℝ) 2, (49 : ℝ) := by
        refine setIntegral_mono_on ((continuous_P2.pow 2).integrableOn_Icc) (by simp)
          measurableSet_Icc fun t ht => ?_
        have := abs_P2_le ht
        nlinarith [abs_nonneg (P2 t), sq_abs (P2 t)]
    _ = 98 := by simp; norm_num

/-- **The tail of `η̂◦`**: `∫_{|ξ| ≥ T} |η̂◦(ξ)|² dξ ≤ 98/(2πT)⁴`. -/
theorem tail_etaO_le {T : ℝ} (hT : 0 < T) :
    ∫ ξ in {ξ : ℝ | T ≤ |ξ|}, ‖𝓕 (fun t => (etaO t : ℂ)) ξ‖ ^ 2 ≤ 98 / (2 * π * T) ^ 4 := by
  set F2 := fun t => (((Icc (0 : ℝ) 2).indicator P2 t : ℝ) : ℂ)
  have hπ := Real.pi_pos
  have hmeas : MeasurableSet {ξ : ℝ | T ≤ |ξ|} :=
    (isClosed_le continuous_const continuous_abs).measurableSet
  have hFL2 := TernaryGoldbach.memLp_fourier integrable_indicator_P2 memLp_indicator_P2
  have hint : Integrable (fun ξ => ‖𝓕 F2 ξ‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hFL2.aestronglyMeasurable).1 hFL2
  have hpl := TernaryGoldbach.integral_norm_sq_fourier integrable_indicator_P2 memLp_indicator_P2
  have hc : 0 < (2 * π * T) ^ 4 := by positivity
  calc ∫ ξ in {ξ : ℝ | T ≤ |ξ|}, ‖𝓕 (fun t => (etaO t : ℂ)) ξ‖ ^ 2
      ≤ ∫ ξ in {ξ : ℝ | T ≤ |ξ|}, ‖𝓕 F2 ξ‖ ^ 2 / (2 * π * T) ^ 4 := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => by positivity)
          (hint.div_const _).integrableOn ?_
        refine (ae_restrict_iff' hmeas).2 (Filter.Eventually.of_forall fun ξ hξ => ?_)
        have hξ0 : ξ ≠ 0 := by
          intro h; simp only [mem_ofPred_eq, h, abs_zero] at hξ; linarith
        dsimp only
        rw [norm_fourier_etaO_eq hξ0, div_pow, ← pow_mul]
        have h1 : (2 * π * T) ^ 4 ≤ (2 * π * |ξ|) ^ (2 * 2) := by
          have : 2 * π * T ≤ 2 * π * |ξ| := by
            have := hξ; simp only [mem_ofPred_eq] at this; nlinarith
          exact pow_le_pow_left₀ (by positivity) this 4
        exact div_le_div_of_nonneg_left (by positivity) hc h1
    _ = (∫ ξ in {ξ : ℝ | T ≤ |ξ|}, ‖𝓕 F2 ξ‖ ^ 2) / (2 * π * T) ^ 4 := MeasureTheory.integral_div _ _
    _ ≤ (∫ ξ, ‖𝓕 F2 ξ‖ ^ 2) / (2 * π * T) ^ 4 :=
        div_le_div_of_nonneg_right
          (setIntegral_le_integral hint (Filter.Eventually.of_forall fun _ => by positivity)) hc.le
    _ ≤ 98 / (2 * π * T) ^ 4 := by
        gcongr
        rw [hpl]; exact integral_norm_sq_indicator_P2_le

end TernaryGoldbach.MajorArcs


/- ===== TernaryGoldbach/Statement.lean ===== -/

/-!
# Statements

The ternary Goldbach conjecture (Helfgott's theorem): every odd integer `n > 5` is a sum of
three primes.  We also define the finite-range versions of the binary and ternary statements
that appear in the reduction of the small cases to numerical verification.
-/

namespace TernaryGoldbach

/-- `n` is a sum of three primes. -/
def IsSumOfThreePrimes (n : ℕ) : Prop :=
  ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n

/-- `n` is a sum of two primes. -/
def IsSumOfTwoPrimes (n : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n

/-- The ternary Goldbach conjecture: every odd `n > 5` is a sum of three primes. -/
def Statement : Prop :=
  ∀ n : ℕ, Odd n → 5 < n → IsSumOfThreePrimes n

/-- Binary Goldbach verified up to `N`: every even `n` with `4 ≤ n ≤ N` is a sum of two primes. -/
def BinaryGoldbachUpTo (N : ℕ) : Prop :=
  ∀ n : ℕ, Even n → 4 ≤ n → n ≤ N → IsSumOfTwoPrimes n

/-- Ternary Goldbach for odd `n` with `5 < n ≤ N`. -/
def TernaryGoldbachUpTo (N : ℕ) : Prop :=
  ∀ n : ℕ, Odd n → 5 < n → n ≤ N → IsSumOfThreePrimes n

/-- Ternary Goldbach for odd `n ≥ C`. -/
def TernaryGoldbachFrom (C : ℕ) : Prop :=
  ∀ n : ℕ, Odd n → C ≤ n → IsSumOfThreePrimes n

/-- A finite verification and an asymptotic result with matching ranges give the full
statement. -/
theorem statement_of_upTo_of_from {C : ℕ} (h₁ : TernaryGoldbachUpTo C)
    (h₂ : TernaryGoldbachFrom C) : Statement := by
  intro n hn h5
  rcases le_or_gt C n with h | h
  · exact h₂ n hn h
  · exact h₁ n hn h5 h.le

/-! ## Hypotheses

The proof rests on two published numerical results, stated here as `Prop`s and passed to the
theorems that need them as `Fact` instances. Each is a large computation, and neither
is formalized. -/

/-- D. Platt [Plab, Thm 7.1], [H, §9.6]: for every primitive character `χ` of conductor `q`, GRH
holds for `L(s, χ)` up to height `10⁸/q` if `q ≤ 3·10⁵` is odd, and up to height
`max(10⁸/q, 200 + 7.5·10⁷/q)` if `q ≤ 4·10⁵` is even. -/
def PlattGRH : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    (Odd q → q ≤ 300000 → ∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      |ρ.im| ≤ 1e8 / q → ρ.re = 1 / 2) ∧
    (Even q → q ≤ 400000 → ∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      |ρ.im| ≤ max (1e8 / q : ℝ) (200 + 7.5e7 / q) → ρ.re = 1 / 2)

/-- [OeSHP14] Oliveira e Silva, Herzog, Pardi, Math. Comp. 83 (2014): every even `4 ≤ n ≤ 4·10¹⁸` is
a sum of two primes. -/
def BinaryGoldbachInput : Prop := BinaryGoldbachUpTo (4 * 10 ^ 18)

/-! ## Proved inputs

`RamareMoebius` is not a hypothesis: `Prelim.ramareMoebius_of_plattGRH` (`Prelim/RamareMoebius.lean`)
proves it from `PlattGRH`, by Helfgott's formalization of `mobius003.tex` (from
Garald1/RSBounds). Inside the development it is passed as a `Fact` instance, which
`Prelim/RamareMoebius.lean` provides from `Fact PlattGRH`. -/

/-- O. Ramaré, Acta Arith. 157 (2013), Cor. 1.4, as cited in [H, (2.21)]:
`|∑_{n ≤ x} μ(n)/n| ≤ 0.03/log x` for `x ≥ 11815`. Proved from `PlattGRH`
(`Prelim.ramareMoebius_of_plattGRH`). -/
def RamareMoebius : Prop :=
  ∀ x : ℝ, 11815 ≤ x →
    |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℝ) / n| ≤ 0.03 / Real.log x

end TernaryGoldbach


/- ===== TernaryGoldbach/CircleMethod.lean ===== -/

/-!
# The circle method (finite form)

For weights `a : ℕ → ℂ` supported on `[0, X]` let `S_a(α) = ∑_{n ≤ X} a(n) e(nα)`.  We prove:

* `integral_e_int`: orthogonality `∫₀¹ e(kα) dα = [k = 0]`;
* `circle_identity`: `∫₀¹ S_a S_b S_c e(-Nα) dα = ∑_{n₁+n₂+n₃=N} a(n₁) b(n₂) c(n₃)`;
* `integral_norm_sq_expSum`: Parseval, `∫₀¹ |S_a|² = ∑ |a(n)|²`;
* `setIntegral_norm_mul_norm_expSum_le`: `∫₀¹ |S_b||S_c| ≤ ‖b‖₂ ‖c‖₂`;
* `norm_integral_minor_le`: the minor arc contribution is `≤ (sup_𝔪 |S_a|) ‖b‖₂ ‖c‖₂`;
* `isSumOfThreePrimes_of_circle`: if the major arcs contribute more than this minor arc
  bound, and the weights are supported on primes, then `N` is a sum of three primes;
* `circle_identity_tsum`: the circle method identity for absolutely summable (infinitely
  supported) weights `T_a(α) = ∑' n, a(n) e(nα)`.

All of this is proved, with no `placeholder`.
-/

open Complex MeasureTheory intervalIntegral Finset

namespace TernaryGoldbach

/-- The additive character `e(t) = exp(2πit)`. -/
noncomputable def e (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * I * t)

theorem e_add (s t : ℝ) : e (s + t) = e s * e t := by
  simp only [e, ofReal_add, mul_add, Complex.exp_add]

theorem e_zero : e 0 = 1 := by simp [e]

theorem continuous_e : Continuous e := by
  unfold e; fun_prop

theorem norm_e (t : ℝ) : ‖e t‖ = 1 := by
  unfold e
  simp [Complex.norm_exp]

/-- Orthogonality of additive characters on `[0, 1]`. -/
theorem integral_e_int (k : ℤ) :
    ∫ α in (0:ℝ)..1, e (k * α) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk; simp [e_zero]
  · have hc : (2 * Real.pi * I * k : ℂ) ≠ 0 := by
      have : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [hpi, I_ne_zero, this]
    have : (fun α : ℝ => e (k * α)) = fun α : ℝ => Complex.exp ((2 * Real.pi * I * k) * α) := by
      funext α; simp only [e]; push_cast; ring_nf
    rw [this, integral_exp_mul_complex hc]
    have h1 : Complex.exp (2 * Real.pi * I * k * ((1:ℝ):ℂ)) = 1 := by
      rw [← Complex.exp_int_mul_two_pi_mul_I k]; push_cast; ring_nf
    simp only [ofReal_one, mul_one] at h1
    simp [h1]

/-- A finite exponential sum `S(α) = ∑_{n ≤ X} a(n) e(nα)`. -/
noncomputable def expSum (X : ℕ) (a : ℕ → ℂ) (α : ℝ) : ℂ :=
  ∑ n ∈ range (X + 1), a n * e (n * α)

theorem continuous_expSum (X : ℕ) (a : ℕ → ℂ) : Continuous (expSum X a) := by
  unfold expSum
  exact continuous_finsetSum _ fun n _ =>
    continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))

theorem integral_const_mul_e_int (z : ℂ) (k : ℤ) :
    ∫ α in (0:ℝ)..1, z * e (k * α) = if k = 0 then z else 0 := by
  rw [intervalIntegral.integral_const_mul, integral_e_int]
  split_ifs <;> simp

theorem intervalIntegrable_const_mul_e (z : ℂ) (k : ℤ) :
    IntervalIntegrable (fun α : ℝ => z * e (k * α)) volume 0 1 :=
  (continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _

theorem integral_sum_e {ι : Type*} (s : Finset ι) (z : ι → ℂ) (k : ι → ℤ) :
    ∫ α in (0:ℝ)..1, ∑ i ∈ s, z i * e (k i * α) = ∑ i ∈ s, if k i = 0 then z i else 0 := by
  rw [intervalIntegral.integral_finsetSum fun i _ => intervalIntegrable_const_mul_e (z i) (k i)]
  exact sum_congr rfl fun i _ => integral_const_mul_e_int _ _

/-- **The circle method identity.**  The weighted number of representations
`∑_{n₁+n₂+n₃=N} a(n₁) b(n₂) c(n₃)` equals `∫₀¹ S_a(α) S_b(α) S_c(α) e(-Nα) dα`. -/
theorem circle_identity (X N : ℕ) (a b c : ℕ → ℂ) :
    ∫ α in (0:ℝ)..1, expSum X a α * expSum X b α * expSum X c α * e (-(N * α)) =
      ∑ n₁ ∈ range (X + 1), ∑ n₂ ∈ range (X + 1), ∑ n₃ ∈ range (X + 1),
        if n₁ + n₂ + n₃ = N then a n₁ * b n₂ * c n₃ else 0 := by
  have key : ∀ α : ℝ, expSum X a α * expSum X b α * expSum X c α * e (-(N * α)) =
      ∑ n₁ ∈ range (X + 1), ∑ n₂ ∈ range (X + 1), ∑ n₃ ∈ range (X + 1),
        a n₁ * b n₂ * c n₃ * e (((n₁ + n₂ + n₃ : ℕ) - N : ℤ) * α) := by
    intro α
    rw [expSum, expSum, expSum, sum_mul_sum, sum_mul, sum_mul]
    refine sum_congr rfl fun n₁ _ => ?_
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun n₂ _ => ?_
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun n₃ _ => ?_
    have : (((n₁ + n₂ + n₃ : ℕ) - N : ℤ) : ℝ) * α = n₁ * α + n₂ * α + n₃ * α + -(N * α) := by
      push_cast; ring
    rw [this, e_add, e_add, e_add]
    ring
  set R := range (X + 1)
  have flat : ∀ α : ℝ, expSum X a α * expSum X b α * expSum X c α * e (-(N * α)) =
      ∑ t ∈ R ×ˢ (R ×ˢ R), a t.1 * b t.2.1 * c t.2.2 *
        e (((t.1 + t.2.1 + t.2.2 : ℕ) - N : ℤ) * α) := by
    intro α
    rw [key, sum_product]
    refine sum_congr rfl fun n₁ _ => ?_
    rw [sum_product]
  simp_rw [flat]
  rw [integral_sum_e, sum_product]
  refine sum_congr rfl fun n₁ _ => ?_
  rw [sum_product]
  refine sum_congr rfl fun n₂ _ => sum_congr rfl fun n₃ _ => ?_
  simp only [sub_eq_zero, Nat.cast_inj]


theorem conj_e (t : ℝ) : (starRingEnd ℂ) (e t) = e (-t) := by
  simp only [e, ← Complex.exp_conj, map_mul, conj_ofReal, conj_I, map_ofNat, ofReal_neg]
  ring_nf

/-- **Parseval's identity** for finite exponential sums. -/
theorem integral_norm_sq_expSum (X : ℕ) (a : ℕ → ℂ) :
    ∫ α in (0:ℝ)..1, ‖expSum X a α‖ ^ 2 = ∑ n ∈ range (X + 1), ‖a n‖ ^ 2 := by
  set R := range (X + 1)
  have key : ∀ α : ℝ, ((‖expSum X a α‖ ^ 2 : ℝ) : ℂ) =
      ∑ t ∈ R ×ˢ R, a t.1 * (starRingEnd ℂ) (a t.2) * e (((t.1 : ℤ) - t.2 : ℤ) * α) := by
    intro α
    rw [ofReal_pow, ← Complex.mul_conj', expSum, map_sum, sum_mul_sum, sum_product]
    refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
    rw [map_mul, conj_e]
    have : (((m : ℤ) - n : ℤ) : ℝ) * α = m * α + -(n * α) := by push_cast; ring
    rw [this, e_add]
    ring
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [key]
  rw [integral_sum_e, sum_product]
  push_cast
  refine sum_congr rfl fun m _ => ?_
  rw [sum_eq_single m]
  · simp [Complex.mul_conj']
  · intro n _ hnm
    have : ((m : ℤ) - n) ≠ 0 := by
      rw [sub_ne_zero]; exact_mod_cast (Ne.symm hnm)
    simp [this]
  · intro h; exact absurd ‹m ∈ R› h


theorem le_sqrt_mul_sqrt_of_forall {P A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (h : ∀ t : ℝ, 0 < t → P ≤ (t * A + C / t) / 2) : P ≤ √A * √C := by
  by_contra hP
  push Not at hP
  have hP0 : 0 < P := lt_of_le_of_lt (by positivity) hP
  rcases hA.eq_or_lt with hA0 | hA0
  · subst hA0
    have := h ((C + 1) / P) (by positivity)
    rw [mul_zero, zero_add, div_div_eq_mul_div] at this
    have h2 : C * P / (C + 1) < 2 * P := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  rcases hC.eq_or_lt with hC0 | hC0
  · subst hC0
    have := h (P / (A + 1)) (by positivity)
    rw [zero_div, add_zero, div_mul_eq_mul_div] at this
    have h2 : P * A / (A + 1) < 2 * P := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  have hsA := Real.sqrt_pos.2 hA0
  have hsC := Real.sqrt_pos.2 hC0
  have := h (√C / √A) (by positivity)
  have e1 : √C / √A * A = √A * √C := by
    field_simp; nlinarith [Real.mul_self_sqrt hA]
  have e2 : C / (√C / √A) = √A * √C := by
    field_simp; nlinarith [Real.mul_self_sqrt hC]
  rw [e1, e2] at this
  linarith


theorem setIntegral_norm_sq_expSum (X : ℕ) (a : ℕ → ℂ) :
    ∫ α in Set.Ioc (0:ℝ) 1, ‖expSum X a α‖ ^ 2 = ∑ n ∈ range (X + 1), ‖a n‖ ^ 2 := by
  rw [← intervalIntegral.integral_of_le zero_le_one, integral_norm_sq_expSum]

/-- Cauchy–Schwarz combined with Parseval:
`∫₀¹ |S_b||S_c| ≤ (∑ |b(n)|²)^{1/2} (∑ |c(n)|²)^{1/2}`. -/
theorem setIntegral_norm_mul_norm_expSum_le (X : ℕ) (b c : ℕ → ℂ) :
    ∫ α in Set.Ioc (0:ℝ) 1, ‖expSum X b α‖ * ‖expSum X c α‖ ≤
      √(∑ n ∈ range (X + 1), ‖b n‖ ^ 2) * √(∑ n ∈ range (X + 1), ‖c n‖ ^ 2) := by
  have hb := (continuous_expSum X b).norm
  have hc := (continuous_expSum X c).norm
  apply le_sqrt_mul_sqrt_of_forall (sum_nonneg fun _ _ => by positivity)
    (sum_nonneg fun _ _ => by positivity)
  intro t ht
  rw [← setIntegral_norm_sq_expSum X b, ← setIntegral_norm_sq_expSum X c]
  calc ∫ α in Set.Ioc (0:ℝ) 1, ‖expSum X b α‖ * ‖expSum X c α‖
      ≤ ∫ α in Set.Ioc (0:ℝ) 1, (t * ‖expSum X b α‖ ^ 2 + ‖expSum X c α‖ ^ 2 / t) / 2 := by
        refine setIntegral_mono (hb.mul hc).integrableOn_Ioc
          (by fun_prop : Continuous fun α =>
            (t * ‖expSum X b α‖ ^ 2 + ‖expSum X c α‖ ^ 2 / t) / 2).integrableOn_Ioc ?_
        intro α
        set x := ‖expSum X b α‖
        set y := ‖expSum X c α‖
        have : 0 ≤ (t * x - y) ^ 2 / t := by positivity
        have e : (t * x - y) ^ 2 / t = t * x ^ 2 + y ^ 2 / t - 2 * (x * y) := by
          field_simp; ring
        linarith
    _ = (t * ∫ α in Set.Ioc (0:ℝ) 1, ‖expSum X b α‖ ^ 2) / 2 +
          ((∫ α in Set.Ioc (0:ℝ) 1, ‖expSum X c α‖ ^ 2) / t) / 2 := by
        rw [MeasureTheory.integral_div, MeasureTheory.integral_add, MeasureTheory.integral_const_mul,
          MeasureTheory.integral_div,
          add_div]
        · exact (by fun_prop : Continuous fun α => t * ‖expSum X b α‖ ^ 2).integrableOn_Ioc
        · exact (by fun_prop : Continuous fun α => ‖expSum X c α‖ ^ 2 / t).integrableOn_Ioc
    _ = _ := by ring


/-- The integrand of the circle method. -/
noncomputable def circleIntegrand (X N : ℕ) (a b c : ℕ → ℂ) (α : ℝ) : ℂ :=
  expSum X a α * expSum X b α * expSum X c α * e (-(N * α))

theorem continuous_circleIntegrand (X N : ℕ) (a b c : ℕ → ℂ) :
    Continuous (circleIntegrand X N a b c) := by
  unfold circleIntegrand
  exact (((continuous_expSum X a).mul (continuous_expSum X b)).mul (continuous_expSum X c)).mul
    (continuous_e.comp (continuous_const.mul continuous_id).neg)

/-- **Minor arc bound.**  If `|S_a| ≤ B` on the minor arcs `𝔪 = (0,1] \ 𝔐`, then the minor
arc contribution is at most `B ‖b‖₂ ‖c‖₂`. -/
theorem norm_integral_minor_le (X N : ℕ) (a b c : ℕ → ℂ) {M : Set ℝ} (hM : MeasurableSet M)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ α ∈ Set.Ioc (0:ℝ) 1 \ M, ‖expSum X a α‖ ≤ B) :
    ‖∫ α in Set.Ioc (0:ℝ) 1 \ M, circleIntegrand X N a b c α‖ ≤
      B * (√(∑ n ∈ range (X + 1), ‖b n‖ ^ 2) * √(∑ n ∈ range (X + 1), ‖c n‖ ^ 2)) := by
  have hbc : Continuous fun α => B * (‖expSum X b α‖ * ‖expSum X c α‖) := by
    have := continuous_expSum X b; have := continuous_expSum X c; fun_prop
  calc ‖∫ α in Set.Ioc (0:ℝ) 1 \ M, circleIntegrand X N a b c α‖
      ≤ ∫ α in Set.Ioc (0:ℝ) 1 \ M, ‖circleIntegrand X N a b c α‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ α in Set.Ioc (0:ℝ) 1 \ M, B * (‖expSum X b α‖ * ‖expSum X c α‖) := by
        refine setIntegral_mono_on
          ((continuous_circleIntegrand X N a b c).norm.integrableOn_Ioc.mono_set Set.sdiff_subset)
          (hbc.integrableOn_Ioc.mono_set Set.sdiff_subset) (measurableSet_Ioc.diff hM) ?_
        intro α hα
        simp only [circleIntegrand, norm_mul, norm_e, mul_one]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (hB α hα) (by positivity)
    _ ≤ ∫ α in Set.Ioc (0:ℝ) 1, B * (‖expSum X b α‖ * ‖expSum X c α‖) :=
        setIntegral_mono_set hbc.integrableOn_Ioc
          (Filter.Eventually.of_forall fun _ => by positivity)
          (Filter.Eventually.of_forall fun _ hx => hx.1)
    _ = B * ∫ α in Set.Ioc (0:ℝ) 1, ‖expSum X b α‖ * ‖expSum X c α‖ :=
        MeasureTheory.integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (setIntegral_norm_mul_norm_expSum_le X b c) hB0

/-- If the weighted representation count is nonzero and the weights are supported on primes,
then `N` is a sum of three primes. -/
theorem isSumOfThreePrimes_of_sum_ne_zero (X N : ℕ) (a b c : ℕ → ℂ)
    (ha : ∀ n, a n ≠ 0 → n.Prime) (hb : ∀ n, b n ≠ 0 → n.Prime) (hc : ∀ n, c n ≠ 0 → n.Prime)
    (h : (∑ n₁ ∈ range (X + 1), ∑ n₂ ∈ range (X + 1), ∑ n₃ ∈ range (X + 1),
        if n₁ + n₂ + n₃ = N then a n₁ * b n₂ * c n₃ else 0) ≠ 0) :
    IsSumOfThreePrimes N := by
  obtain ⟨n₁, -, h⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨n₂, -, h⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨n₃, -, h⟩ := exists_ne_zero_of_sum_ne_zero h
  split_ifs at h with hN
  · refine ⟨n₁, n₂, n₃, ha _ ?_, hb _ ?_, hc _ ?_, hN⟩ <;> intro h0 <;> simp [h0] at h
  · exact absurd rfl h

/-- **The circle method criterion.**  Let `a, b, c` be weights supported on primes `≤ X`.
Split `(0, 1]` into major arcs `𝔐` and minor arcs `𝔪 = (0,1] \ 𝔐`.  If the major arc
contribution has real part `≥ L`, `|S_a| ≤ B` on the minor arcs, and
`B ‖b‖₂ ‖c‖₂ < L`, then `N` is a sum of three primes.

This is exactly the shape of Helfgott's argument: the paper's major-arc theorem gives `L`,
its minor-arc theorem gives `B`, and the remaining work is checking the final inequality. -/
theorem isSumOfThreePrimes_of_circle (X N : ℕ) (a b c : ℕ → ℂ)
    (ha : ∀ n, a n ≠ 0 → n.Prime) (hb : ∀ n, b n ≠ 0 → n.Prime) (hc : ∀ n, c n ≠ 0 → n.Prime)
    {M : Set ℝ} (hM : MeasurableSet M) {L B : ℝ} (hB0 : 0 ≤ B)
    (hmajor : L ≤ (∫ α in Set.Ioc (0:ℝ) 1 ∩ M, circleIntegrand X N a b c α).re)
    (hminor : ∀ α ∈ Set.Ioc (0:ℝ) 1 \ M, ‖expSum X a α‖ ≤ B)
    (hineq : B * (√(∑ n ∈ range (X + 1), ‖b n‖ ^ 2) * √(∑ n ∈ range (X + 1), ‖c n‖ ^ 2)) < L) :
    IsSumOfThreePrimes N := by
  apply isSumOfThreePrimes_of_sum_ne_zero X N a b c ha hb hc
  rw [← circle_identity]
  have hsplit := integral_inter_add_sdiff hM
    ((continuous_circleIntegrand X N a b c).integrableOn_Ioc (a := 0) (b := 1) (μ := volume))
  have htot : ∫ α in (0:ℝ)..1, expSum X a α * expSum X b α * expSum X c α * e (-(N * α)) =
      ∫ α in Set.Ioc (0:ℝ) 1, circleIntegrand X N a b c α :=
    intervalIntegral.integral_of_le zero_le_one
  rw [htot, ← hsplit]
  intro h0
  have hmin := norm_integral_minor_le X N a b c hM hB0 hminor
  have hre := congrArg Complex.re h0
  rw [add_re, zero_re] at hre
  have := neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans hmin)
  linarith

/-! ## Absolutely convergent exponential series -/

/-- An absolutely convergent exponential series `T_a(α) = ∑ₙ a(n) e(nα)`. -/
noncomputable def expTsum (a : ℕ → ℂ) (α : ℝ) : ℂ := ∑' n, a n * e (n * α)

theorem norm_mul_e (z : ℂ) (t : ℝ) : ‖z * e t‖ = ‖z‖ := by
  rw [norm_mul, norm_e, mul_one]

theorem abs_e (t : ℝ) : ‖e t‖ = 1 := norm_e t

theorem continuous_expTsum {a : ℕ → ℂ} (ha : Summable fun n => ‖a n‖) :
    Continuous (expTsum a) :=
  continuous_tsum (fun _ => continuous_const.mul (continuous_e.comp
    (continuous_const.mul continuous_id))) ha (fun _ _ => (norm_mul_e _ _).le)

theorem setIntegral_const_mul_e_int (z : ℂ) (k : ℤ) :
    ∫ α in Set.Ioc (0:ℝ) 1, z * e (k * α) = if k = 0 then z else 0 := by
  rw [← intervalIntegral.integral_of_le zero_le_one, integral_const_mul_e_int]

/-- **Circle method identity for absolutely convergent series.** -/
theorem circle_identity_tsum (N : ℕ) {a b c : ℕ → ℂ} (ha : Summable fun n => ‖a n‖)
    (hb : Summable fun n => ‖b n‖) (hc : Summable fun n => ‖c n‖) :
    IntegrableOn (fun α => expTsum a α * expTsum b α * expTsum c α * e (-(N * α)))
        (Set.Ioc 0 1) ∧
      ∫ α in Set.Ioc (0:ℝ) 1, expTsum a α * expTsum b α * expTsum c α * e (-(N * α)) =
        ∑ n₁ ∈ range (N + 1), ∑ n₂ ∈ range (N + 1), ∑ n₃ ∈ range (N + 1),
          if n₁ + n₂ + n₃ = N then a n₁ * b n₂ * c n₃ else 0 := by
  have hcont : Continuous fun α => expTsum a α * expTsum b α * expTsum c α * e (-(N * α)) :=
    (((continuous_expTsum ha).mul (continuous_expTsum hb)).mul (continuous_expTsum hc)).mul
      (continuous_e.comp (continuous_const.mul continuous_id).neg)
  refine ⟨hcont.integrableOn_Ioc, ?_⟩
  -- Summability of the coefficients of the triple product.
  have hab : Summable fun z : ℕ × ℕ => ‖a z.1‖ * ‖b z.2‖ :=
    summable_mul_of_summable_norm (f := fun n => ‖a n‖) (g := fun n => ‖b n‖)
      (by simpa using ha) (by simpa using hb)
  have habc : Summable fun t : (ℕ × ℕ) × ℕ => ‖a t.1.1‖ * ‖b t.1.2‖ * ‖c t.2‖ :=
    summable_mul_of_summable_norm (f := fun z : ℕ × ℕ => ‖a z.1‖ * ‖b z.2‖)
      (g := fun n => ‖c n‖) (by simpa using hab) (by simpa using hc)
  set F : (ℕ × ℕ) × ℕ → ℝ → ℂ := fun t α =>
    a t.1.1 * b t.1.2 * c t.2 * e (((t.1.1 + t.1.2 + t.2 : ℕ) - N : ℤ) * α)
  have hF : ∀ α : ℝ, expTsum a α * expTsum b α * expTsum c α * e (-(N * α)) = ∑' t, F t α := by
    intro α
    have h1 : Summable fun n => ‖a n * e (n * α)‖ := by simpa [norm_mul, abs_e] using ha
    have h2 : Summable fun n => ‖b n * e (n * α)‖ := by simpa [norm_mul, abs_e] using hb
    have h3 : Summable fun n => ‖c n * e (n * α)‖ := by simpa [norm_mul, abs_e] using hc
    have h12 : Summable fun z : ℕ × ℕ => ‖a z.1 * e (z.1 * α) * (b z.2 * e (z.2 * α))‖ := by
      simpa [norm_mul, abs_e] using hab
    rw [expTsum, expTsum, expTsum, tsum_mul_tsum_of_summable_norm h1 h2,
      tsum_mul_tsum_of_summable_norm h12 h3, ← tsum_mul_right]
    refine tsum_congr fun t => ?_
    simp only [F]
    have : (((t.1.1 + t.1.2 + t.2 : ℕ) - N : ℤ) : ℝ) * α =
        t.1.1 * α + t.1.2 * α + t.2 * α + -(N * α) := by push_cast; ring
    rw [this, e_add, e_add, e_add]
    ring
  simp_rw [hF]
  have hFint : ∀ t, Integrable (F t) (volume.restrict (Set.Ioc (0:ℝ) 1)) := fun t =>
    (continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))).integrableOn_Ioc
  have hFnorm : ∀ t, ∫ α in Set.Ioc (0:ℝ) 1, ‖F t α‖ = ‖a t.1.1‖ * ‖b t.1.2‖ * ‖c t.2‖ := by
    intro t
    simp [F, abs_e]
  rw [← integral_tsum_of_summable_integral_norm hFint (by simpa only [hFnorm] using habc)]
  simp only [F, setIntegral_const_mul_e_int, sub_eq_zero, Nat.cast_inj]
  rw [tsum_eq_sum (s := (range (N + 1) ×ˢ range (N + 1)) ×ˢ range (N + 1))]
  · rw [sum_product, sum_product]
  · intro t ht
    apply if_neg
    intro h
    apply ht
    simp only [Finset.mem_product, Finset.mem_range] at h ⊢
    omega

end TernaryGoldbach


/- ===== TernaryGoldbach/Helfgott/Defs.lean ===== -/

/-!
# Helfgott's objects

Definitions of the smoothing functions, exponential sums and major arcs used in the final
chapter of H. A. Helfgott, *The ternary Goldbach problem*, arXiv:1501.05438v2 [H].

[H, Ch. 14] works with

* `η₊(t) = h₂₀₀(t) · t · e^{-t²/2}` [H, (7.4)] where `h_H(t) = ∫₀^∞ h(t/y) F_H(y) dy/y` [H, (7.6)],
  `h(t) = t²(2 - t)³ e^{t - 1/2}` on `[0, 2]` (zero elsewhere) [H, (7.5)],
  `F_H(y) = sin(H log y)/(π log y)`;
* `η_*(t) = (η₂ *_M φ)(κt)` with `κ = 49`, `φ(t) = t² e^{-t²/2}`, and
  `η₂(t) = 4 max(log 2 - |log 2t|, 0) = (η₁ *_M η₁)(t)`, `η₁ = 2 · 1_{[1/2, 1]}` [H, (11.10)]
  (the opening of [H, Ch. 14] misprints `η₁` as `2 · 1_{[-1/2, 1/2]}`);
* `S_η(α, x) = ∑ₙ ArithmeticFunction.vonMangoldt(n) e(αn) η(n/x)` [H, (10.1)];
* the major arcs `𝔐_{δ₀,r}` of [H, (10.5)] with `δ₀ = 8`, `r = 150000`;
* `x = N / (2 + 9/(196 √(2π)))` [H, (14.15)].
-/

open Complex MeasureTheory ArithmeticFunction

namespace TernaryGoldbach.Helfgott

/-- Mellin convolution `(f *_M g)(t) = ∫₀^∞ f(r) g(t/r) dr/r`. -/
noncomputable def mellinConv (f g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ r in Set.Ioi (0:ℝ), f r * g (t / r) / r

/-- `h(t) = t²(2 - t)³ e^{t - 1/2}` on `[0, 2]`, zero elsewhere [H, (7.5)]. -/
noncomputable def hBase (t : ℝ) : ℝ :=
  if t ∈ Set.Icc (0:ℝ) 2 then t ^ 2 * (2 - t) ^ 3 * Real.exp (t - 1 / 2) else 0

/-- `F_H(y) = sin(H log y) / (π log y)` [H, (7.6)]. -/
noncomputable def F (H y : ℝ) : ℝ := Real.sin (H * Real.log y) / (Real.pi * Real.log y)

/-- `h_H(t) = ∫₀^∞ h(t/y) F_H(y) dy/y` [H, (7.6)]. -/
noncomputable def hH (H t : ℝ) : ℝ :=
  ∫ y in Set.Ioi (0:ℝ), hBase (t / y) * F H y / y

/-- `η₊(t) = h₂₀₀(t) · t · e^{-t²/2}` [H, (7.4)]. -/
noncomputable def etaPlus (t : ℝ) : ℝ := hH 200 t * t * Real.exp (-t ^ 2 / 2)

/-- `η₂(t) = 4 max(log 2 - |log 2t|, 0)` for `t > 0` (and `0` for `t ≤ 0`) [H, (11.10)]. -/
noncomputable def eta2 (t : ℝ) : ℝ :=
  if 0 < t then 4 * max (Real.log 2 - |Real.log (2 * t)|) 0 else 0

/-- `φ(t) = t² e^{-t²/2}`. -/
noncomputable def phi (t : ℝ) : ℝ := t ^ 2 * Real.exp (-t ^ 2 / 2)

/-- `κ = 49`. -/
def κ : ℝ := 49

/-- `η_*(t) = (η₂ *_M φ)(κt)`. -/
noncomputable def etaStar (t : ℝ) : ℝ := mellinConv eta2 phi (κ * t)

/-- The smoothed exponential sum `S_η(α, x) = ∑ₙ ArithmeticFunction.vonMangoldt(n) η(n/x) e(nα)` [H, (10.1)]. -/
noncomputable def S (η : ℝ → ℝ) (x α : ℝ) : ℂ :=
  ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n * η (n / x) : ℝ) : ℂ) * e (n * α)

/-- The major arcs `𝔐_{δ₀,r}` [H, (10.5)], lifted from `ℝ/ℤ` to `ℝ`: intervals of radius
`δ₀r/(2qx)` around `a/q` for odd `q ≤ r`, and of radius `δ₀r/(qx)` for even `q ≤ 2r`,
where `gcd(a, q) = 1`. -/
noncomputable def majorArcs (δ₀ r x : ℝ) : Set ℝ :=
  (⋃ (q : ℕ) (_ : 1 ≤ q ∧ (q : ℝ) ≤ r ∧ Odd q) (a : ℤ) (_ : IsCoprime a (q : ℤ)),
      Set.Ioo (a / q - δ₀ * r / (2 * q * x)) (a / q + δ₀ * r / (2 * q * x))) ∪
  (⋃ (q : ℕ) (_ : 1 ≤ q ∧ (q : ℝ) ≤ 2 * r ∧ Even q) (a : ℤ) (_ : IsCoprime a (q : ℤ)),
      Set.Ioo (a / q - δ₀ * r / (q * x)) (a / q + δ₀ * r / (q * x)))

theorem measurableSet_majorArcs (δ₀ r x : ℝ) : MeasurableSet (majorArcs δ₀ r x) := by
  unfold majorArcs
  refine MeasurableSet.union ?_ ?_ <;>
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => measurableSet_Ioo

/-- Helfgott's parameter `r₀ = 150000`. -/
def r₀ : ℝ := 150000

/-- `x = N / (2 + 9/(196 √(2π)))` [H, (14.15)]. -/
noncomputable def xOf (N : ℕ) : ℝ := N / (2 + 9 / (196 * √(2 * Real.pi)))

/-- The circle method integrand `S_{η₊}(α, x)² S_{η_*}(α, x) e(-Nα)` of [H, (14.50)]. -/
noncomputable def integrand (N : ℕ) (α : ℝ) : ℂ :=
  S etaPlus (xOf N) α ^ 2 * S etaStar (xOf N) α * e (-(N * α))

open Classical in
/-- The weighted count of representations `N = n₁ + n₂ + n₃` with every `nᵢ` satisfying `P`:
`∑ ArithmeticFunction.vonMangoldt(n₁)ArithmeticFunction.vonMangoldt(n₂)ArithmeticFunction.vonMangoldt(n₃) η₊(n₁/x) η₊(n₂/x) η_*(n₃/x)` (the left side of [H, (14.50)]). -/
noncomputable def repSum (P : ℕ → Prop) (N : ℕ) : ℝ :=
  ∑ n₁ ∈ Finset.range (N + 1), ∑ n₂ ∈ Finset.range (N + 1), ∑ n₃ ∈ Finset.range (N + 1),
    if n₁ + n₂ + n₃ = N ∧ P n₁ ∧ P n₂ ∧ P n₃ then
      ArithmeticFunction.vonMangoldt n₁ * ArithmeticFunction.vonMangoldt n₂ * ArithmeticFunction.vonMangoldt n₃ * etaPlus (n₁ / xOf N) * etaPlus (n₂ / xOf N) *
        etaStar (n₃ / xOf N)
    else 0

end TernaryGoldbach.Helfgott


/- ===== TernaryGoldbach/Helfgott/Decay.lean ===== -/

/-!
# Decay of Helfgott's smoothing functions

We prove Gaussian decay bounds

* `|η₊(t)| ≤ (2000/π) t e^{-t²/2}` (via `|h_H(t)| ≤ 10 H / π`), and
* `|η_*(t)| ≤ 144 κ² t² e^{-κ²t²/2}`,

for `t ≥ 0`.  From these, `∑ₙ ArithmeticFunction.vonMangoldt(n) |η(n/x)|` converges for `x > 0`, so `S_η(α, x)` is an
absolutely (and uniformly) convergent series.  The constants are crude; we only need
summability.

Proved, with no `placeholder`.
-/

open MeasureTheory
open ArithmeticFunction (vonMangoldt_nonneg vonMangoldt_le_log)
open scoped ArithmeticFunction.vonMangoldt

namespace TernaryGoldbach.Helfgott

/-! ## Summability from Gaussian decay -/

/-- `e^{-ct²} ≤ e^{1/(4c)} e^{-t}`. -/
theorem exp_neg_sq_le (c t : ℝ) (hc : 0 < c) :
    Real.exp (-c * t ^ 2) ≤ Real.exp (1 / (4 * c)) * Real.exp (-t) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have : 0 ≤ c * (t - 1 / (2 * c)) ^ 2 := by positivity
  have e : c * (t - 1 / (2 * c)) ^ 2 = c * t ^ 2 - t + 1 / (4 * c) := by
    field_simp; ring
  linarith

/-- If `|η(t)| ≤ C tᵏ e^{-ct²}` for `t ≥ 0`, then `∑ₙ ArithmeticFunction.vonMangoldt(n) |η(n/x)|` converges for `x > 0`. -/
theorem summable_vonMangoldt_mul {η : ℝ → ℝ} {x C c : ℝ} {k : ℕ} (hx : 0 < x) (hc : 0 < c)
    (hη : ∀ t, 0 ≤ t → |η t| ≤ C * t ^ k * Real.exp (-c * t ^ 2)) :
    Summable fun n : ℕ => ‖((ArithmeticFunction.vonMangoldt n * η (n / x) : ℝ) : ℂ)‖ := by
  have hs := (Real.summable_pow_mul_exp_neg_nat_mul (k + 1) (inv_pos.2 hx)).mul_left
    (|C| * (x⁻¹) ^ k * Real.exp (1 / (4 * c)))
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hs
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg vonMangoldt_nonneg]
  have ht : (0:ℝ) ≤ n / x := by positivity
  have hΛ : ArithmeticFunction.vonMangoldt n ≤ n := vonMangoldt_le_log.trans (Real.log_le_self (Nat.cast_nonneg n))
  calc ArithmeticFunction.vonMangoldt n * |η (n / x)| ≤ n * (|C| * (n / x) ^ k * (Real.exp (1 / (4 * c)) * Real.exp (-(n / x)))) := by
        refine mul_le_mul hΛ ((hη _ ht).trans ?_) (abs_nonneg _) (Nat.cast_nonneg n)
        refine mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
          (exp_neg_sq_le c _ hc) (Real.exp_pos _).le (by positivity)
    _ = _ := by
        rw [div_eq_mul_inv, mul_pow, neg_mul, mul_comm (x⁻¹) (n : ℝ)]
        ring

/-! ## `η_*` -/

theorem eta2_nonneg (r : ℝ) : 0 ≤ eta2 r := by
  unfold eta2; split_ifs <;> positivity

theorem eta2_le (r : ℝ) : eta2 r ≤ 3 := by
  unfold eta2
  have := Real.log_two_lt_d9
  split_ifs
  · have : max (Real.log 2 - |Real.log (2 * r)|) 0 ≤ Real.log 2 :=
      max_le (by linarith [abs_nonneg (Real.log (2 * r))]) (Real.log_nonneg (by norm_num))
    linarith
  · norm_num

theorem eta2_eq_zero {r : ℝ} (h : r ∉ Set.Ioo (1/4 : ℝ) 1) : eta2 r = 0 := by
  unfold eta2
  split_ifs with hr
  · simp only [Set.mem_Ioo, not_and_or, not_lt] at h
    rw [max_eq_right, mul_zero]
    rw [sub_nonpos]
    rcases h with h | h
    · rw [abs_of_nonpos (Real.log_nonpos (by positivity) (by linarith))]
      have : Real.log (2 * r) ≤ Real.log (1/2) := Real.log_le_log (by positivity) (by linarith)
      rw [one_div, Real.log_inv] at this
      linarith
    · rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
      exact Real.log_le_log (by norm_num) (by linarith)
  · rfl

theorem phi_le {u s : ℝ} (hu : 0 ≤ u) (h1 : u ≤ s) (h2 : s ≤ 4 * u) :
    phi s ≤ 16 * u ^ 2 * Real.exp (-u ^ 2 / 2) := by
  unfold phi
  have hs : 0 ≤ s := hu.trans h1
  apply mul_le_mul _ _ (Real.exp_pos _).le (by positivity)
  · nlinarith
  · rw [Real.exp_le_exp]
    have : u ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hu h1 2
    linarith

theorem abs_mellinConv_eta2_phi_le {u : ℝ} (hu : 0 ≤ u) :
    |mellinConv eta2 phi u| ≤ 144 * u ^ 2 * Real.exp (-u ^ 2 / 2) := by
  set K := 3 * (16 * u ^ 2 * Real.exp (-u ^ 2 / 2)) * 4
  have hK : 0 ≤ K := by positivity
  set g := (Set.Ioo (1/4 : ℝ) 1).indicator fun _ => K
  have hgint : Integrable g := by
    refine (integrable_indicator_iff measurableSet_Ioo).2 ?_
    exact integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hbound : ∀ r, ‖eta2 r * phi (u / r) / r‖ ≤ g r := by
    intro r
    by_cases hr : r ∈ Set.Ioo (1/4 : ℝ) 1
    · simp only [g, Set.indicator_of_mem hr]
      obtain ⟨h1, h2⟩ := hr
      have hr0 : 0 < r := by linarith
      have hphi0 : 0 ≤ phi (u / r) := by unfold phi; positivity
      have hphi := phi_le (s := u / r) hu ((le_div_iff₀ hr0).2 (by nlinarith))
        ((div_le_iff₀ hr0).2 (by nlinarith))
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (eta2_nonneg r),
        abs_of_nonneg hphi0, abs_of_pos hr0, div_le_iff₀ hr0]
      calc eta2 r * phi (u / r) ≤ 3 * (16 * u ^ 2 * Real.exp (-u ^ 2 / 2)) :=
            mul_le_mul (eta2_le r) hphi hphi0 (by norm_num)
        _ ≤ K * r := by
            simp only [K]; nlinarith [show (0:ℝ) ≤ 16 * u ^ 2 * Real.exp (-u ^ 2 / 2) by positivity]
    · rw [eta2_eq_zero hr, zero_mul, zero_div, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => hK) r
  have := norm_integral_le_of_norm_le (μ := volume.restrict (Set.Ioi 0)) hgint.integrableOn
    (Filter.Eventually.of_forall hbound)
  rw [Real.norm_eq_abs] at this
  refine (this.trans (setIntegral_le_integral hgint
    (Filter.Eventually.of_forall fun r => Set.indicator_nonneg (fun _ _ => hK) r))).trans ?_
  rw [MeasureTheory.integral_indicator measurableSet_Ioo, setIntegral_const,
    Real.volume_real_Ioo_of_le (by norm_num), smul_eq_mul]
  simp only [K]
  nlinarith [show (0:ℝ) ≤ u ^ 2 * Real.exp (-u ^ 2 / 2) by positivity]

theorem abs_etaStar_le {t : ℝ} (ht : 0 ≤ t) :
    |etaStar t| ≤ 144 * κ ^ 2 * t ^ 2 * Real.exp (-(κ ^ 2 / 2) * t ^ 2) := by
  have := abs_mellinConv_eta2_phi_le (u := κ * t) (by rw [κ]; positivity)
  unfold etaStar
  have e1 : 144 * κ ^ 2 * t ^ 2 * Real.exp (-(κ ^ 2 / 2) * t ^ 2) =
      144 * (κ * t) ^ 2 * Real.exp (-(κ * t) ^ 2 / 2) := by ring_nf
  rw [e1]; exact this

/-! ## `η₊` -/

theorem hBase_eq_zero {u : ℝ} (hu : 2 ≤ u) : hBase u = 0 := by
  unfold hBase
  split_ifs with h
  · have : u = 2 := le_antisymm h.2 hu
    subst this; norm_num
  · rfl

/-- `e^{-1/2} ≤ 1/1.625`. -/
theorem exp_neg_half_le : Real.exp (-(1 / 2)) ≤ 1 / 1.625 := by
  have h := Real.quadratic_le_exp_of_nonneg (x := 1 / 2) (by norm_num)
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

theorem abs_hBase_le (u : ℝ) : |hBase u| ≤ 5 * u ^ 2 := by
  unfold hBase
  split_ifs with h
  · obtain ⟨h0, h2⟩ := h
    -- `(2 - u)³ = 8 (1 - u/2)³ ≤ 8 e^{-3u/2}`, so `(2 - u)³ e^{u - 1/2} ≤ 8 e^{-1/2} ≤ 5`.
    have h1 : 1 - u / 2 ≤ Real.exp (-(u / 2)) := by linarith [Real.add_one_le_exp (-(u / 2))]
    have h3 : (1 - u / 2) ^ 3 ≤ Real.exp (-(u / 2)) ^ 3 :=
      pow_le_pow_left₀ (by linarith) h1 3
    have key : (2 - u) ^ 3 * Real.exp (u - 1 / 2) ≤ 5 := by
      have e1 : (2 - u) ^ 3 = 8 * (1 - u / 2) ^ 3 := by ring
      have e2 : Real.exp (-(u / 2)) ^ 3 * Real.exp (u - 1 / 2) = Real.exp (-(u / 2) - 1 / 2) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
      have e3 : Real.exp (-(u / 2) - 1 / 2) ≤ Real.exp (-(1 / 2)) :=
        Real.exp_le_exp.2 (by linarith)
      have := exp_neg_half_le
      rw [e1]
      calc 8 * (1 - u / 2) ^ 3 * Real.exp (u - 1 / 2)
          ≤ 8 * Real.exp (-(u / 2)) ^ 3 * Real.exp (u - 1 / 2) := by gcongr
        _ = 8 * Real.exp (-(u / 2) - 1 / 2) := by rw [mul_assoc, e2]
        _ ≤ 5 := by linarith
    have h3' : 0 ≤ (2 - u) ^ 3 := pow_nonneg (by linarith) 3
    rw [abs_of_nonneg (by positivity)]
    calc u ^ 2 * (2 - u) ^ 3 * Real.exp (u - 1 / 2)
        = u ^ 2 * ((2 - u) ^ 3 * Real.exp (u - 1 / 2)) := by ring
      _ ≤ u ^ 2 * 5 := by gcongr
      _ = 5 * u ^ 2 := by ring
  · simp; positivity

theorem abs_F_le {H : ℝ} (hH : 0 ≤ H) (y : ℝ) : |F H y| ≤ H / Real.pi := by
  unfold F
  rcases eq_or_ne (Real.log y) 0 with h | h
  · simp [h]; positivity
  · rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, div_le_div_iff₀ (by positivity) Real.pi_pos]
    have := Real.abs_sin_le_abs (x := H * Real.log y)
    rw [abs_mul, abs_of_nonneg hH] at this
    nlinarith [Real.pi_pos]

theorem abs_hH_le {H : ℝ} (hH0 : 0 ≤ H) {t : ℝ} (ht : 0 ≤ t) :
    |hH H t| ≤ 10 * H / Real.pi := by
  rcases ht.eq_or_lt with h0 | ht
  · subst h0
    have : hH H 0 = 0 := by
      unfold hH; simp [hBase]
    rw [this, abs_zero]; positivity
  set K := 5 * (H / Real.pi) * t ^ 2
  have hK : 0 ≤ K := by positivity
  have ht2 : 0 < t / 2 := by positivity
  set g := (Set.Ioi (t / 2)).indicator fun y : ℝ => K * y ^ (-3 : ℝ)
  have hgint : Integrable g := by
    refine (integrable_indicator_iff measurableSet_Ioi).2 ?_
    exact (integrableOn_Ioi_rpow_of_lt (by norm_num) ht2).const_mul K
  have hg0 : ∀ y, 0 ≤ g y := fun y => Set.indicator_nonneg
    (fun y hy => mul_nonneg hK (Real.rpow_nonneg (ht2.le.trans (le_of_lt hy)) _)) y
  have hbound : ∀ᵐ y ∂(volume.restrict (Set.Ioi (0:ℝ))),
      ‖hBase (t / y) * F H y / y‖ ≤ g y := by
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun y hy => ?_)
    have hy : (0:ℝ) < y := hy
    by_cases hyt : y ∈ Set.Ioi (t / 2)
    · simp only [g, Set.indicator_of_mem hyt]
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hy, div_le_iff₀ hy]
      have hrp : y ^ (-3 : ℝ) * y = (y ^ 2)⁻¹ := by
        rw [Real.rpow_neg hy.le, show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
        field_simp
      calc |hBase (t / y)| * |F H y| ≤ 5 * (t / y) ^ 2 * (H / Real.pi) :=
            mul_le_mul (abs_hBase_le _) (abs_F_le hH0 y) (abs_nonneg _) (by positivity)
        _ = K * y ^ (-3 : ℝ) * y := by
            rw [mul_assoc K, hrp]; simp only [K]; field_simp
    · have : 2 ≤ t / y := by
        simp only [Set.mem_Ioi, not_lt] at hyt
        rw [le_div_iff₀ hy]; linarith
      rw [hBase_eq_zero this, zero_mul, zero_div, norm_zero]
      exact hg0 y
  have := norm_integral_le_of_norm_le hgint.integrableOn hbound
  rw [Real.norm_eq_abs] at this
  refine (this.trans (setIntegral_le_integral hgint (Filter.Eventually.of_forall hg0))).trans ?_
  rw [MeasureTheory.integral_indicator measurableSet_Ioi, MeasureTheory.integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num) ht2]
  have : (t / 2) ^ ((-3 : ℝ) + 1) = 4 / t ^ 2 := by
    rw [show (-3 : ℝ) + 1 = -((2:ℕ):ℝ) by norm_num, Real.rpow_neg ht2.le, Real.rpow_natCast]
    field_simp; ring
  rw [this]
  simp only [K]
  apply le_of_eq
  field_simp
  ring

theorem abs_etaPlus_le {t : ℝ} (ht : 0 ≤ t) :
    |etaPlus t| ≤ 10 * 200 / Real.pi * t ^ 1 * Real.exp (-(1 / 2) * t ^ 2) := by
  unfold etaPlus
  rw [abs_mul, abs_mul, abs_of_nonneg ht, abs_of_pos (Real.exp_pos _), pow_one]
  have : -(1 / 2) * t ^ 2 = -t ^ 2 / 2 := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (abs_hH_le (by norm_num) ht) ht)
    (Real.exp_pos _).le

/-! ## Summability of the coefficients of `S_{η₊}` and `S_{η_*}` -/

theorem summable_etaPlus {x : ℝ} (hx : 0 < x) :
    Summable fun n : ℕ => ‖((ArithmeticFunction.vonMangoldt n * etaPlus (n / x) : ℝ) : ℂ)‖ :=
  summable_vonMangoldt_mul hx (by norm_num) fun _ ht => abs_etaPlus_le ht

theorem summable_etaStar {x : ℝ} (hx : 0 < x) :
    Summable fun n : ℕ => ‖((ArithmeticFunction.vonMangoldt n * etaStar (n / x) : ℝ) : ℂ)‖ :=
  summable_vonMangoldt_mul hx (by rw [κ]; norm_num) fun _ ht => abs_etaStar_le ht

end TernaryGoldbach.Helfgott


/- ===== TernaryGoldbach/Helfgott/Eta2.lean ===== -/

/-!
# Explicit formulas for `η₂`

`η₂(t) = 4 log(4t)` on `[1/4, 1/2]`, `η₂(t) = -4 log t` on `[1/2, 1]`, and `|η₂|₁ = 1`
[H, (6.1)].  `η₂` is continuous and compactly supported, and its total variation is
`|η₂'|₁ = 8 log 2` (`eVariationOn_eta2`).

Proved, with no `placeholder`.
-/

open Real MeasureTheory

namespace TernaryGoldbach.Helfgott

theorem eta2_eq_left {t : ℝ} (h1 : 1 / 4 ≤ t) (h2 : t ≤ 1 / 2) : eta2 t = 4 * Real.log (4 * t) := by
  have ht : 0 < t := by linarith
  have hl : Real.log (2 * t) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  have h4 : Real.log (4 * t) = Real.log 2 + Real.log (2 * t) := by
    rw [← Real.log_mul (by norm_num) (by linarith)]; ring_nf
  have h40 : 0 ≤ Real.log (4 * t) := Real.log_nonneg (by linarith)
  unfold eta2
  rw [if_pos ht, abs_of_nonpos hl, max_eq_left (by linarith)]
  rw [h4]; ring

theorem eta2_eq_right {t : ℝ} (h1 : 1 / 2 ≤ t) (h2 : t ≤ 1) : eta2 t = -4 * Real.log t := by
  have ht : 0 < t := by linarith
  have hl : 0 ≤ Real.log (2 * t) := Real.log_nonneg (by linarith)
  have h2t : Real.log (2 * t) = Real.log 2 + Real.log t := Real.log_mul (by norm_num) (by linarith)
  have hlt : Real.log t ≤ 0 := Real.log_nonpos ht.le h2
  unfold eta2
  rw [if_pos ht, abs_of_nonneg hl, max_eq_left (by linarith)]
  rw [h2t]; ring

theorem continuousOn_eta2 : ContinuousOn eta2 (Set.Icc (1 / 4) 1) := by
  have hc : ContinuousOn (fun t : ℝ => 4 * max (Real.log 2 - |Real.log (2 * t)|) 0)
      (Set.Icc (1 / 4) 1) := by
    refine ContinuousOn.mul continuousOn_const (ContinuousOn.sup ?_ continuousOn_const)
    refine continuousOn_const.sub (ContinuousOn.abs ?_)
    exact (continuousOn_const.mul continuousOn_id).log fun t ht => by
      change (2 : ℝ) * t ≠ 0
      exact (mul_pos two_pos (lt_of_lt_of_le (by norm_num) ht.1)).ne'
  refine hc.congr fun t ht => ?_
  simp only [Set.mem_Icc] at ht
  simp only [eta2, if_pos (show (0:ℝ) < t by linarith)]

/-- `|η₂|₁ = 1`. -/
theorem integral_abs_eta2 : ∫ t, |eta2 t| = 1 := by
  have habs : (fun t => |eta2 t|) = (Set.Icc (1 / 4 : ℝ) 1).indicator eta2 := by
    funext t
    by_cases ht : t ∈ Set.Icc (1 / 4 : ℝ) 1
    · rw [Set.indicator_of_mem ht, abs_of_nonneg (eta2_nonneg t)]
    · rw [Set.indicator_of_notMem ht, eta2_eq_zero (fun h => ht (Set.Ioo_subset_Icc_self h)),
        abs_zero]
  rw [habs, MeasureTheory.integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num)]
  have hii : ∀ a b, 1 / 4 ≤ a → b ≤ 1 → a ≤ b → IntervalIntegrable eta2 volume a b := by
    intro a b ha hb hab
    refine (continuousOn_eta2.mono ?_).intervalIntegrable
    rw [Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc ha hb
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 2)
    (hii _ _ le_rfl (by norm_num) (by norm_num)) (hii _ _ (by norm_num) le_rfl (by norm_num))]
  have hL : ∫ t in (1 / 4 : ℝ)..1 / 2, eta2 t = 2 * Real.log 2 - 1 := by
    rw [intervalIntegral.integral_congr (g := fun t => 4 * Real.log (4 * t)) fun t ht => by
      rw [Set.uIcc_of_le (by norm_num)] at ht; exact eta2_eq_left ht.1 ht.2]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun t => Real.log t) (by norm_num : (4:ℝ) ≠ 0),
      integral_log]
    norm_num
    ring
  have hR : ∫ t in (1 / 2 : ℝ)..1, eta2 t = 2 - 2 * Real.log 2 := by
    rw [intervalIntegral.integral_congr (g := fun t => -4 * Real.log t) fun t ht => by
      rw [Set.uIcc_of_le (by norm_num)] at ht; exact eta2_eq_right ht.1 ht.2]
    rw [intervalIntegral.integral_const_mul,
      integral_log]
    simp only [Real.log_one, one_div, Real.log_inv]
    ring
  rw [hL, hR]; ring

/-- `η₂(t) = 4 max(log 2 - |log(2 max(t, 1/8))|, 0)` for all `t`. -/
theorem eta2_eq_clamp (t : ℝ) :
    eta2 t = 4 * max (Real.log 2 - |Real.log (2 * max t (1 / 8))|) 0 := by
  rcases le_or_gt t (1 / 8) with ht | ht
  · rw [max_eq_right ht]
    have h1 : Real.log (2 * (1 / 8 : ℝ)) = -(2 * Real.log 2) := by
      rw [show (2 * (1 / 8 : ℝ)) = (2 ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]; push_cast; ring
    have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    rw [h1, abs_neg, abs_of_pos (by linarith), max_eq_right (by linarith)]
    rw [eta2_eq_zero (fun h => by linarith [h.1])]; simp
  · rw [max_eq_left ht.le, eta2, if_pos (by linarith)]

theorem continuous_eta2 : Continuous eta2 := by
  have : eta2 = fun t => 4 * max (Real.log 2 - |Real.log (2 * max t (1 / 8))|) 0 :=
    funext eta2_eq_clamp
  rw [this]
  refine continuous_const.mul (Continuous.max ?_ continuous_const)
  refine continuous_const.sub (Continuous.abs ?_)
  exact (continuous_const.mul (continuous_id.max continuous_const)).log fun t =>
    (mul_pos two_pos (lt_of_lt_of_le (show (0 : ℝ) < 1 / 8 by norm_num) (le_max_right t _))).ne'

theorem hasCompactSupport_eta2 : HasCompactSupport eta2 := by
  refine HasCompactSupport.intro (isCompact_Icc (a := 1 / 4) (b := 1)) fun t ht => ?_
  exact eta2_eq_zero fun h => ht (Set.Ioo_subset_Icc_self h)

theorem monotoneOn_eta2 : MonotoneOn eta2 (Set.Icc (1 / 4) (1 / 2)) := by
  intro s hs t ht hst
  rw [eta2_eq_left hs.1 hs.2, eta2_eq_left ht.1 ht.2]
  exact mul_le_mul_of_nonneg_left
    (Real.log_le_log (mul_pos (by norm_num) (lt_of_lt_of_le (by norm_num) hs.1))
      (mul_le_mul_of_nonneg_left hst (by norm_num))) (by norm_num)

theorem antitoneOn_eta2 : AntitoneOn eta2 (Set.Icc (1 / 2) 1) := by
  intro s hs t ht hst
  rw [eta2_eq_right hs.1 hs.2, eta2_eq_right ht.1 ht.2]
  have := Real.log_le_log (by linarith [hs.1]) hst
  linarith

/-- The total variation of `η₂` is `|η₂'|₁ = 8 log 2` [H, (6.1)]. -/
theorem eVariationOn_eta2 : eVariationOn eta2 Set.univ = ENNReal.ofReal (8 * Real.log 2) := by
  -- Reduce to `[1/4, 1]` by clamping.
  set φ : ℝ → ℝ := fun t => max (1 / 4) (min t 1)
  have hφ : MonotoneOn φ Set.univ := fun s _ t _ hst => max_le_max le_rfl (min_le_min hst le_rfl)
  have hcomp : eta2 ∘ φ = eta2 := by
    funext t
    simp only [Function.comp, φ]
    rcases le_or_gt t (1 / 4) with h | h
    · rw [min_eq_left (by linarith), max_eq_left h, eta2_eq_zero (fun h' => by linarith [h'.1]),
        eta2_eq_zero (fun h' => by linarith [h'.1])]
    rcases le_or_gt t 1 with h' | h'
    · rw [min_eq_left h', max_eq_right h.le]
    · rw [min_eq_right h'.le, max_eq_right (by norm_num), eta2_eq_zero (fun h'' => by linarith [h''.2]),
        eta2_eq_zero (fun h'' => by linarith [h''.2])]
  have himg : φ '' Set.univ = Set.Icc (1 / 4) 1 := by
    ext y; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Icc, φ]
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
    · rintro ⟨h1, h2⟩; exact ⟨y, by rw [min_eq_left h2, max_eq_right h1]⟩
  have h1 := eVariationOn.comp_eq_of_monotoneOn eta2 φ hφ
  rw [hcomp, himg] at h1
  rw [h1]
  have hsplit := eVariationOn.Icc_add_Icc eta2 (s := Set.univ) (a := 1 / 4) (b := 1 / 2) (c := 1)
    (by norm_num) (by norm_num) (Set.mem_univ _)
  simp only [Set.univ_inter] at hsplit
  rw [← hsplit]
  have hL := monotoneOn_eta2.eVariationOn_eq (a := 1 / 4) (b := 1 / 2)
    ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩
  rw [Set.inter_self] at hL
  -- The decreasing half, via `t ↦ 3/2 - t`.
  set ψ : ℝ → ℝ := fun t => 3 / 2 - t
  have hψ : AntitoneOn ψ (Set.Icc (1 / 2) 1) := fun s _ t _ hst => by simp only [ψ]; linarith
  have hR := eVariationOn.comp_eq_of_antitoneOn eta2 ψ hψ
  have himg2 : ψ '' Set.Icc (1 / 2) 1 = Set.Icc (1 / 2) 1 := by
    ext y; simp only [Set.mem_image, Set.mem_Icc, ψ]
    constructor
    · rintro ⟨t, ⟨h1, h2⟩, rfl⟩; constructor <;> linarith
    · rintro ⟨h1, h2⟩; exact ⟨3 / 2 - y, ⟨by linarith, by linarith⟩, by ring⟩
  rw [himg2] at hR
  have hmono : MonotoneOn (eta2 ∘ ψ) (Set.Icc (1 / 2) 1) := by
    intro s hs t ht hst
    simp only [Function.comp, ψ]
    exact antitoneOn_eta2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
      ⟨by linarith [hs.2], by linarith [hs.1]⟩ (by linarith)
  have hR2 := hmono.eVariationOn_eq (a := 1 / 2) (b := 1) ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩
  rw [Set.inter_self, hR] at hR2
  rw [hL, hR2]
  simp only [Function.comp, ψ]
  have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have v1 : eta2 (1 / 2) - eta2 (1 / 4) = 4 * Real.log 2 := by
    rw [eta2_eq_left (by norm_num) le_rfl, eta2_eq_left le_rfl (by norm_num)]
    rw [show (4 : ℝ) * (1 / 4) = 1 by norm_num, show (4 : ℝ) * (1 / 2) = 2 by norm_num,
      Real.log_one]; ring
  have v2 : eta2 (3 / 2 - 1) - eta2 (3 / 2 - 1 / 2) = 4 * Real.log 2 := by
    rw [show (3 / 2 - 1 / 2 : ℝ) = 1 by norm_num, show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num,
      eta2_eq_right le_rfl (by norm_num), eta2_eq_right (by norm_num) le_rfl, Real.log_one,
      one_div, Real.log_inv]; ring
  rw [v1, v2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  ring_nf

end TernaryGoldbach.Helfgott


/- ===== TernaryGoldbach/Helfgott/SupNorms.lean ===== -/

/-!
# Sup-norm bounds for `η_*`

* `|η_*(t)| ≤ 1.414`, [H, (14.21)]: `|φ|_∞ ≤ 2/e` and `∫₀^∞ η₂(r) dr/r = 4 (log 2)²`
  (`abs_etaStar_le_1414`). The non-prime terms (14.51) use it.
* `|η_*(t)| ≤ 6.2`, cruder, from `η₂ ≤ 4 log 2`, `φ ≤ 2/e` and `supp η₂ ⊆ [1/4, 1]`
  (`abs_mellinConv_eta2_phi_le_const`). The base gap of the minor arcs uses it.

For `η₊`, `HHBound.lean` proves `|η₊(t)| ≤ 1.94` against [H, (14.3)]'s `1.079955`.

Proved, with no `placeholder`.
-/

open MeasureTheory

namespace TernaryGoldbach.Helfgott

/-- `t e^{-t²/2} ≤ 1/1.625` (the true maximum is `e^{-1/2} ≈ 0.6065`). -/
theorem mul_exp_neg_sq_half_le (t : ℝ) : t * Real.exp (-(1 / 2) * t ^ 2) ≤ 1 / 1.625 := by
  have h1 := Real.quadratic_le_exp_of_nonneg (x := 1 / 2) (by norm_num)
  have h2 := Real.add_one_le_exp ((t ^ 2 - 1) / 2)
  have hsplit : Real.exp (t ^ 2 / 2) = Real.exp (1 / 2) * Real.exp ((t ^ 2 - 1) / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hge : 1.625 * t ≤ Real.exp (t ^ 2 / 2) := by
    rw [hsplit]
    have hpos : 0 ≤ (t ^ 2 - 1) / 2 + 1 := by nlinarith
    calc 1.625 * t ≤ 1.625 * ((t ^ 2 - 1) / 2 + 1) := by nlinarith [sq_nonneg (t - 1)]
      _ ≤ Real.exp (1 / 2) * Real.exp ((t ^ 2 - 1) / 2) := by
          apply mul_le_mul (by linarith) h2 hpos (Real.exp_pos _).le
  have hexp : Real.exp (-(1 / 2) * t ^ 2) = (Real.exp (t ^ 2 / 2))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [hexp, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith

theorem eta2_le_four_log_two (r : ℝ) : eta2 r ≤ 4 * 0.6931471808 := by
  unfold eta2
  have := Real.log_two_lt_d9
  split_ifs
  · have : max (Real.log 2 - |Real.log (2 * r)|) 0 ≤ Real.log 2 :=
      max_le (by linarith [abs_nonneg (Real.log (2 * r))]) (Real.log_nonneg (by norm_num))
    linarith
  · norm_num

/-- `φ(s) = s² e^{-s²/2} ≤ 2/e ≤ 0.7358`. -/
theorem phi_le_two_div_e (s : ℝ) : phi s ≤ 0.7358 := by
  unfold phi
  have hw := Real.add_one_le_exp (s ^ 2 / 2 - 1)
  have he : Real.exp (-1) ≤ 0.3679 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos 1)]
    nlinarith [Real.exp_one_gt_d9]
  have hprod : Real.exp (s ^ 2 / 2 - 1) * Real.exp (-s ^ 2 / 2) = Real.exp (-1) := by
    rw [← Real.exp_add]; congr 1; ring
  have hpos := (Real.exp_pos (-s ^ 2 / 2)).le
  calc s ^ 2 * Real.exp (-s ^ 2 / 2) = 2 * ((s ^ 2 / 2) * Real.exp (-s ^ 2 / 2)) := by ring
    _ ≤ 2 * (Real.exp (s ^ 2 / 2 - 1) * Real.exp (-s ^ 2 / 2)) := by
        gcongr; linarith
    _ = 2 * Real.exp (-1) := by rw [hprod]
    _ ≤ 0.7358 := by linarith

theorem abs_mellinConv_eta2_phi_le_const (u : ℝ) : |mellinConv eta2 phi u| ≤ 6.2 := by
  set K : ℝ := 4 * 0.6931471808 * 0.7358 * 4
  have hK : 0 ≤ K := by norm_num
  set g := (Set.Ioo (1/4 : ℝ) 1).indicator fun _ => K
  have hgint : Integrable g := by
    refine (integrable_indicator_iff measurableSet_Ioo).2 ?_
    exact integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hbound : ∀ r, ‖eta2 r * phi (u / r) / r‖ ≤ g r := by
    intro r
    by_cases hr : r ∈ Set.Ioo (1/4 : ℝ) 1
    · simp only [g, Set.indicator_of_mem hr]
      obtain ⟨h1, h2⟩ := hr
      have hr0 : 0 < r := by linarith
      have hphi0 : 0 ≤ phi (u / r) := by unfold phi; positivity
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (eta2_nonneg r),
        abs_of_nonneg hphi0, abs_of_pos hr0, div_le_iff₀ hr0]
      calc eta2 r * phi (u / r) ≤ 4 * 0.6931471808 * 0.7358 :=
            mul_le_mul (eta2_le_four_log_two r) (phi_le_two_div_e _) hphi0 (by norm_num)
        _ ≤ K * r := by simp only [K]; nlinarith
    · rw [eta2_eq_zero hr, zero_mul, zero_div, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => hK) r
  have := norm_integral_le_of_norm_le (μ := volume.restrict (Set.Ioi 0)) hgint.integrableOn
    (Filter.Eventually.of_forall hbound)
  rw [Real.norm_eq_abs] at this
  refine (this.trans (setIntegral_le_integral hgint
    (Filter.Eventually.of_forall fun r => Set.indicator_nonneg (fun _ _ => hK) r))).trans ?_
  rw [MeasureTheory.integral_indicator measurableSet_Ioo, setIntegral_const,
    Real.volume_real_Ioo_of_le (by norm_num), smul_eq_mul]
  simp only [K]
  norm_num

theorem continuousOn_eta2_div : ContinuousOn (fun r => eta2 r / r) (Set.Icc (1 / 4) 1) :=
  continuous_eta2.continuousOn.div continuousOn_id fun r hr => by
    show r ≠ 0; exact ne_of_gt (by linarith [hr.1])

/-- `∫₀^∞ η₂(r) dr/r = (∫ η₁(r) dr/r)² = 4 (log 2)²`. -/
theorem integral_eta2_div : ∫ r in Set.Ioi (0 : ℝ), eta2 r / r = 4 * Real.log 2 ^ 2 := by
  have hzero : ∀ r ∈ Set.Ioi (0 : ℝ) \ Set.Ioc (1 / 4) 1, eta2 r / r = 0 := by
    intro r hr
    have : r ∉ Set.Ioo (1 / 4 : ℝ) 1 := fun h => hr.2 ⟨h.1, h.2.le⟩
    rw [eta2_eq_zero this, zero_div]
  have hsub : Set.Ioc (1 / 4 : ℝ) 1 ⊆ Set.Ioi 0 := fun r hr =>
    show (0 : ℝ) < r by linarith [hr.1]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsub hzero,
    ← intervalIntegral.integral_of_le (by norm_num)]
  have hint : IntervalIntegrable (fun r => eta2 r / r) volume (1 / 4) 1 :=
    (continuousOn_eta2_div.mono (by rw [Set.uIcc_of_le (by norm_num)])).intervalIntegrable
  have hint1 : IntervalIntegrable (fun r => eta2 r / r) volume (1 / 4) (1 / 2) := by
    refine hint.mono_set ?_
    rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
    exact Set.Icc_subset_Icc le_rfl (by norm_num)
  have hint2 : IntervalIntegrable (fun r => eta2 r / r) volume (1 / 2) 1 := by
    refine hint.mono_set ?_
    rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
    exact Set.Icc_subset_Icc (by norm_num) le_rfl
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  -- `[1/4, 1/2]`: antiderivative `2 (log 4r)²`.
  have hL : ∫ r in (1 / 4 : ℝ)..(1 / 2), eta2 r / r = 2 * Real.log 2 ^ 2 := by
    have hcongr : Set.EqOn (fun r => eta2 r / r) (fun r => 4 * Real.log (4 * r) / r)
        (Set.uIcc (1 / 4) (1 / 2)) := by
      intro r hr
      rw [Set.uIcc_of_le (by norm_num)] at hr
      simp only [eta2_eq_left hr.1 hr.2]
    rw [intervalIntegral.integral_congr hcongr]
    have hderiv : ∀ r ∈ Set.uIcc (1 / 4 : ℝ) (1 / 2),
        HasDerivAt (fun r => 2 * Real.log (4 * r) ^ 2) (4 * Real.log (4 * r) / r) r := by
      intro r hr
      rw [Set.uIcc_of_le (by norm_num)] at hr
      have hr0 : r ≠ 0 := ne_of_gt (by linarith [hr.1])
      have h4 : (4 : ℝ) * r ≠ 0 := ne_of_gt (by linarith [hr.1])
      have hl : HasDerivAt (fun y : ℝ => Real.log (4 * y)) (4 / (4 * r)) r := by
        have := ((hasDerivAt_id' r).const_mul 4).log h4
        simpa using this
      have h := (hl.fun_pow 2).const_mul 2
      exact h.congr_deriv (by field_simp [hr0]; ring)
    have hcont : ContinuousOn (fun r => 4 * Real.log (4 * r) / r) (Set.uIcc (1 / 4) (1 / 2)) := by
      rw [Set.uIcc_of_le (by norm_num)]
      have hlog : ContinuousOn (fun r : ℝ => Real.log (4 * r)) (Set.Icc (1 / 4) (1 / 2)) :=
        ContinuousOn.log (by fun_prop) fun r hr => by
          show (4 : ℝ) * r ≠ 0; exact ne_of_gt (by linarith [hr.1])
      exact (continuousOn_const.mul hlog).div continuousOn_id fun r hr => by
        show r ≠ 0; exact ne_of_gt (by linarith [hr.1])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    norm_num
  -- `[1/2, 1]`: antiderivative `-2 (log r)²`.
  have hR : ∫ r in (1 / 2 : ℝ)..1, eta2 r / r = 2 * Real.log 2 ^ 2 := by
    have hcongr : Set.EqOn (fun r => eta2 r / r) (fun r => -4 * Real.log r / r)
        (Set.uIcc (1 / 2) 1) := by
      intro r hr
      rw [Set.uIcc_of_le (by norm_num)] at hr
      simp only [eta2_eq_right hr.1 hr.2]
    rw [intervalIntegral.integral_congr hcongr]
    have hderiv : ∀ r ∈ Set.uIcc (1 / 2 : ℝ) 1,
        HasDerivAt (fun r => -2 * Real.log r ^ 2) (-4 * Real.log r / r) r := by
      intro r hr
      rw [Set.uIcc_of_le (by norm_num)] at hr
      have hr0 : r ≠ 0 := ne_of_gt (by linarith [hr.1])
      have h := ((Real.hasDerivAt_log hr0).fun_pow 2).const_mul (-2)
      exact h.congr_deriv (by field_simp [hr0]; ring)
    have hcont : ContinuousOn (fun r => -4 * Real.log r / r) (Set.uIcc (1 / 2) 1) := by
      rw [Set.uIcc_of_le (by norm_num)]
      have hlog : ContinuousOn (fun r : ℝ => Real.log r) (Set.Icc (1 / 2) 1) :=
        ContinuousOn.log continuousOn_id fun r hr => by
          show r ≠ 0; exact ne_of_gt (by linarith [hr.1])
      exact (continuousOn_const.mul hlog).div continuousOn_id fun r hr => by
        show r ≠ 0; exact ne_of_gt (by linarith [hr.1])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    have : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
    rw [this]
    norm_num
  rw [hL, hR]
  ring

theorem integrableOn_eta2_div : IntegrableOn (fun r => eta2 r / r) (Set.Ioi 0) := by
  refine IntegrableOn.of_forall_sdiff_eq_zero
    ((continuousOn_eta2_div.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)
    measurableSet_Ioi ?_
  intro r hr
  have : r ∉ Set.Ioo (1 / 4 : ℝ) 1 := fun h => hr.2 ⟨h.1, h.2.le⟩
  rw [eta2_eq_zero this, zero_div]

/-- `φ(s) = s² e^{-s²/2} ≤ 2/e ≤ 0.73576`. -/
theorem phi_le_073576 (s : ℝ) : phi s ≤ 0.73576 := by
  unfold phi
  have hw := Real.add_one_le_exp (s ^ 2 / 2 - 1)
  have he : Real.exp (-1) ≤ 0.36788 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos 1)]
    nlinarith [Real.exp_one_gt_d9]
  have hprod : Real.exp (s ^ 2 / 2 - 1) * Real.exp (-s ^ 2 / 2) = Real.exp (-1) := by
    rw [← Real.exp_add]; congr 1; ring
  have hpos := (Real.exp_pos (-s ^ 2 / 2)).le
  calc s ^ 2 * Real.exp (-s ^ 2 / 2) = 2 * ((s ^ 2 / 2) * Real.exp (-s ^ 2 / 2)) := by ring
    _ ≤ 2 * (Real.exp (s ^ 2 / 2 - 1) * Real.exp (-s ^ 2 / 2)) := by
        gcongr; linarith
    _ = 2 * Real.exp (-1) := by rw [hprod]
    _ ≤ 0.73576 := by linarith

/-- [H, (14.21)]: `|η_*|_∞ ≤ 1.414`, from `|φ|_∞ ≤ 2/e` and `∫ η₂(r) dr/r = 4 (log 2)²`. -/
theorem abs_mellinConv_eta2_phi_le_1414 (u : ℝ) : |mellinConv eta2 phi u| ≤ 1.414 := by
  have hbound : ∀ᵐ r ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ‖eta2 r * phi (u / r) / r‖ ≤ 0.73576 * (eta2 r / r) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun r (hr : 0 < r) => ?_
    have hphi0 : 0 ≤ phi (u / r) := by unfold phi; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (by have := eta2_nonneg r; positivity)]
    rw [mul_div_assoc', mul_comm (0.73576 : ℝ), mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (phi_le_073576 _) hr.le)
      (eta2_nonneg r) |>.trans_eq (by ring)
  have h := norm_integral_le_of_norm_le (integrableOn_eta2_div.const_mul 0.73576) hbound
  rw [Real.norm_eq_abs, MeasureTheory.integral_const_mul, integral_eta2_div] at h
  unfold mellinConv
  refine h.trans ?_
  have := Real.log_two_lt_d9
  have := Real.log_two_gt_d9
  nlinarith

theorem abs_etaStar_le_1414 (t : ℝ) : |etaStar t| ≤ 1.414 :=
  abs_mellinConv_eta2_phi_le_1414 _

end TernaryGoldbach.Helfgott


/- ===== TernaryGoldbach/Helfgott/HHBound.lean ===== -/

/-!
# Sup norms of `η₊` without Appendix A

`|h_H(t)| ≤ 5Hε²/π + (6/π) e^{1/2}` (`abs_hH_le_eps`): after `y = t/u`,
`h_H(t) = ∫_0^2 h(u) F_H(t/u) du/u`; integrate by parts against `Γ(u) = -G_H(log(t/u))`, where
`G_H(z) = ∫_0^z sin(Hv)/(πv) dv` satisfies `|G_H| ≤ 3/π` (a second integration by parts beyond
`1/H`), and use that `h` has total variation `2h(1) = 2e^{1/2}`.  Hence `|h₂₀₀| ≤ 3.15`,
`|η₊| ≤ 1.94` and `t|η₊(t)| ≤ 2.32` ([H, (14.3), (14.24)] have `1.079955` and `1.19073`, from the
finer analysis of Appendix A; ours suffice for (14.28) as used here).
-/

open Real MeasureTheory Set intervalIntegral

namespace TernaryGoldbach.Helfgott

/-- The continuous version of `v ↦ F_H(e^v) = sin(Hv)/(πv)`. -/
noncomputable def sH (H v : ℝ) : ℝ := H / π * Real.sinc (H * v)

theorem continuous_sH (H : ℝ) : Continuous (sH H) :=
  continuous_const.mul (Real.continuous_sinc.comp (continuous_const.mul continuous_id))

theorem sH_eq {H v : ℝ} (hH : H ≠ 0) (hv : v ≠ 0) : sH H v = Real.sin (H * v) / (π * v) := by
  unfold sH; rw [Real.sinc_of_ne_zero (mul_ne_zero hH hv)]
  have := Real.pi_pos
  field_simp

theorem sH_neg (H v : ℝ) : sH H (-v) = sH H v := by
  unfold sH; rw [mul_neg, Real.sinc_neg]

theorem abs_sH_le {H : ℝ} (hH : 0 ≤ H) (v : ℝ) : |sH H v| ≤ H / π := by
  unfold sH
  rw [abs_mul, abs_of_nonneg (by have := Real.pi_pos; positivity)]
  have := Real.abs_sinc_le_one (H * v)
  have : 0 ≤ H / π := by have := Real.pi_pos; positivity
  nlinarith

theorem abs_mul_neg_div_le {c H w : ℝ} (hc : 0 ≤ c) (hH : 0 < H) (hw : |w| ≤ 1) :
    |c * (-w / H)| ≤ c * (1 / H) := by
  rw [abs_mul, abs_of_nonneg hc, abs_div, abs_neg, abs_of_pos hH]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hw hH.le) hc

/-- `G_H(z) = ∫_0^z sin(Hv)/(πv) dv = Si(Hz)/π`. -/
noncomputable def GH (H z : ℝ) : ℝ := ∫ v in (0 : ℝ)..z, sH H v

theorem GH_bound_pos {H z : ℝ} (hH : 0 < H) (hz : 0 ≤ z) : |GH H z| ≤ 3 / π := by
  have hπ := Real.pi_pos
  set a := 1 / H with ha
  have ha0 : 0 < a := by positivity
  have hint : ∀ c d : ℝ, IntervalIntegrable (sH H) volume c d :=
    fun c d => (continuous_sH H).intervalIntegrable c d
  -- the part near `0`
  have hnear : ∀ w, 0 ≤ w → w ≤ a → |∫ v in (0:ℝ)..w, sH H v| ≤ 1 / π := by
    intro w hw0 hwa
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := w) (C := H / π)
      (f := sH H) (fun v _ => by rw [Real.norm_eq_abs]; exact abs_sH_le hH.le v)
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hw0] at h
    refine h.trans ?_
    calc H / π * w ≤ H / π * a := mul_le_mul_of_nonneg_left hwa (by positivity)
      _ = 1 / π := by rw [ha]; field_simp
  rcases le_or_gt z a with hza | hza
  · exact (hnear z hz hza).trans (by
      have : (1 : ℝ) / π ≤ 3 / π := div_le_div_of_nonneg_right (by norm_num) hπ.le
      exact this)
  -- the far part, by parts
  have hsplit : GH H z = (∫ v in (0:ℝ)..a, sH H v) + ∫ v in a..z, sH H v :=
    (intervalIntegral.integral_add_adjacent_intervals (hint 0 a) (hint a z)).symm
  have hfar : |∫ v in a..z, sH H v| ≤ 2 / π := by
    have hz0 : 0 < z := lt_trans ha0 hza
    -- `sH = (1/(πv)) · sin(Hv)` on `[a, z]`
    have hcongr : ∫ v in a..z, sH H v = ∫ v in a..z, (1 / (π * v)) * Real.sin (H * v) := by
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [Set.uIcc_of_le hza.le] at hv
      have hv0 : 0 < v := lt_of_lt_of_le ha0 hv.1
      rw [sH_eq hH.ne' hv0.ne']; field_simp
    rw [hcongr]
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (u := fun v => 1 / (π * v)) (u' := fun v => -(1 / (π * v ^ 2)))
      (v := fun v => -Real.cos (H * v) / H) (v' := fun v => Real.sin (H * v))
      (a := a) (b := z)
      (by
        refine ContinuousOn.div continuousOn_const (continuousOn_const.mul continuousOn_id) ?_
        intro v hv; rw [Set.uIcc_of_le hza.le] at hv
        have : 0 < v := lt_of_lt_of_le ha0 hv.1
        exact (mul_pos Real.pi_pos this).ne')
      (by fun_prop)
      (by
        intro v hv
        rw [min_eq_left hza.le, max_eq_right hza.le] at hv
        have hv0 : 0 < v := lt_trans ha0 hv.1
        have h1 : HasDerivAt (fun v => π * v) π v := by
          simpa using (hasDerivAt_id v).const_mul π
        have h2 := h1.inv (by positivity)
        convert h2.const_mul 1 using 1
        · ext w; simp [div_eq_mul_inv]
        · field_simp)
      (by
        intro v _
        have h1 : HasDerivAt (fun v => H * v) H v := by simpa using (hasDerivAt_id v).const_mul H
        have h2 := (Real.hasDerivAt_cos (H * v)).comp v h1
        convert (h2.neg).div_const H using 1
        · ext w; simp [Function.comp]
        · field_simp)
      (by
        apply ContinuousOn.intervalIntegrable
        refine ContinuousOn.neg (ContinuousOn.div continuousOn_const ?_ ?_)
        · have hc : Continuous (fun v : ℝ => π * v ^ 2) :=
            continuous_const.mul (continuous_id.pow 2)
          exact hc.continuousOn
        · intro v hv; rw [Set.uIcc_of_le hza.le] at hv
          exact mul_ne_zero Real.pi_ne_zero (pow_ne_zero 2 (ha0.trans_le hv.1).ne'))
      (Continuous.intervalIntegrable (by fun_prop : Continuous fun v => Real.sin (H * v)) a z)
    rw [hibp]
    -- bound the three terms
    have hb1 : |1 / (π * z) * (-Real.cos (H * z) / H)| ≤ 1 / (π * H * z) := by
      refine (abs_mul_neg_div_le (by positivity) hH (Real.abs_cos_le_one _)).trans (le_of_eq ?_)
      field_simp
    have hb2 : |1 / (π * a) * (-Real.cos (H * a) / H)| ≤ 1 / π := by
      refine (abs_mul_neg_div_le (by positivity) hH (Real.abs_cos_le_one _)).trans (le_of_eq ?_)
      rw [ha]; field_simp
    have hs : Continuous (fun v : ℝ => v ^ 2) := continuous_id.pow 2
    have hvpos (v : ℝ) (hv : v ∈ Set.uIcc a z) : 0 < v := by
      rw [Set.uIcc_of_le hza.le] at hv
      exact ha0.trans_le hv.1
    have hp : Continuous (fun v : ℝ => π * v ^ 2) := continuous_const.mul hs
    have hcos : Continuous (fun v : ℝ => -Real.cos (H * v) / H) :=
      (Real.continuous_cos.comp ((continuous_const (y := H)).mul continuous_id)).neg.div_const H
    have hcont : ContinuousOn (fun v : ℝ => -(1 / (π * v ^ 2)) * (-Real.cos (H * v) / H)) (Set.uIcc a z) :=
      ((continuousOn_const.div hp.continuousOn
        (fun v hv => mul_ne_zero Real.pi_ne_zero (pow_ne_zero 2 (hvpos v hv).ne'))).neg).mul hcos.continuousOn
    have hcont2 : ContinuousOn (fun v : ℝ => 1 / (π * H) * (1 / v ^ 2)) (Set.uIcc a z) :=
      continuousOn_const.mul (continuousOn_const.div hs.continuousOn
        (fun v hv => pow_ne_zero 2 (hvpos v hv).ne'))
    have hb3 : |∫ v in a..z, -(1 / (π * v ^ 2)) * (-Real.cos (H * v) / H)| ≤
        1 / (π * H) * (1 / a - 1 / z) := by
      refine (intervalIntegral.abs_integral_le_integral_abs hza.le).trans ?_
      have hmono : ∫ v in a..z, |-(1 / (π * v ^ 2)) * (-Real.cos (H * v) / H)| ≤
          ∫ v in a..z, 1 / (π * H) * (1 / v ^ 2) := by
        refine intervalIntegral.integral_mono_on hza.le (hcont.abs.intervalIntegrable)
          hcont2.intervalIntegrable fun v hv => ?_
        have hv0 : 0 < v := lt_of_lt_of_le ha0 hv.1
        have e : -(1 / (π * v ^ 2)) * (-Real.cos (H * v) / H) =
            1 / (π * v ^ 2) * (-(-Real.cos (H * v)) / H) := by ring
        rw [e]
        refine (abs_mul_neg_div_le (by positivity) hH ?_).trans (le_of_eq ?_)
        · rw [abs_neg]; exact Real.abs_cos_le_one _
        · ring
      refine hmono.trans (le_of_eq ?_)
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hd : ∀ v ∈ Set.uIcc a z, HasDerivAt (fun v : ℝ => -(1 / v)) (1 / v ^ 2) v := by
        intro v hv
        rw [Set.uIcc_of_le hza.le] at hv
        have hv0 : v ≠ 0 := (lt_of_lt_of_le ha0 hv.1).ne'
        have h := (hasDerivAt_inv hv0).neg
        have hf : (-fun y : ℝ => y⁻¹) = (fun v : ℝ => -(1 / v)) := by
          funext y; simp [one_div]
        rw [hf] at h
        exact h.congr_deriv (show - -(v ^ 2)⁻¹ = 1 / v ^ 2 by simp [one_div])
      have hcont3 : ContinuousOn (fun v : ℝ => 1 / v ^ 2) (Set.uIcc a z) := by
        refine ContinuousOn.div continuousOn_const hs.continuousOn ?_
        intro v hv; rw [Set.uIcc_of_le hza.le] at hv
        exact pow_ne_zero 2 (ha0.trans_le hv.1).ne'
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont3.intervalIntegrable]
      ring
    have hsum : 1 / (π * H * z) + 1 / π + 1 / (π * H) * (1 / a - 1 / z) = 2 / π := by
      rw [ha]; field_simp; ring
    rw [abs_le] at hb1 hb2 hb3 ⊢
    constructor <;> linarith [hb1.1, hb1.2, hb2.1, hb2.2, hb3.1, hb3.2]
  rw [hsplit]
  have h1 := hnear a ha0.le le_rfl
  have e : 1 / π + 2 / π = 3 / π := by ring
  rw [abs_le] at h1 hfar ⊢
  constructor <;> linarith [h1.1, h1.2, hfar.1, hfar.2]

theorem GH_neg (H z : ℝ) : GH H (-z) = -GH H z := by
  unfold GH
  have h1 : ∫ v in (0:ℝ)..-z, sH H v = ∫ v in (0:ℝ)..-z, sH H (-v) :=
    intervalIntegral.integral_congr fun v _ => (sH_neg H v).symm
  rw [h1, intervalIntegral.integral_comp_neg (fun v => sH H v), neg_neg, neg_zero,
    intervalIntegral.integral_symm]

theorem GH_bound {H : ℝ} (hH : 0 < H) (z : ℝ) : |GH H z| ≤ 3 / π := by
  rcases le_or_gt 0 z with hz | hz
  · exact GH_bound_pos hH hz
  · have := GH_bound_pos hH (z := -z) (by linarith)
    rwa [GH_neg, abs_neg] at this

/-- `h(u) = u²(2-u)³e^{u-1/2}` as a smooth function. -/
noncomputable def hP (u : ℝ) : ℝ := u ^ 2 * (2 - u) ^ 3 * Real.exp (u - 1 / 2)

/-- `h'(u) = e^{u-1/2} u (2-u)² (1-u)(4+u)`. -/
noncomputable def hP' (u : ℝ) : ℝ := Real.exp (u - 1 / 2) * u * (2 - u) ^ 2 * (1 - u) * (4 + u)

private theorem hP_nonneg_on (u : ℝ) (hu : u ≤ 2) : 0 ≤ hP u := by
  unfold hP
  have hpow : 0 ≤ (2 - u) ^ 3 := pow_nonneg (sub_nonneg.mpr hu) 3
  have hprod : 0 ≤ u ^ 2 * (2 - u) ^ 3 := mul_nonneg (sq_nonneg u) hpow
  exact mul_nonneg hprod (Real.exp_pos (u - 1 / 2)).le

theorem hasDerivAt_hP (u : ℝ) : HasDerivAt hP (hP' u) u := by
  have h1 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
  have h2 : HasDerivAt (fun u : ℝ => (2 - u) ^ 3) (3 * (2 - u) ^ 2 * (-1)) u := by
    have hc : HasDerivAt (fun u : ℝ => 2 - u) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub 2
    have h := (hasDerivAt_pow 3 (2 - u)).comp u hc
    exact h.congr_deriv (by norm_num)
  have h3 : HasDerivAt (fun u : ℝ => Real.exp (u - 1 / 2)) (Real.exp (u - 1 / 2)) u := by
    have hu : HasDerivAt (fun x : ℝ => x - 1 / 2) 1 u :=
      (hasDerivAt_id u).sub_const (1 / 2)
    simpa only [Function.comp_def, mul_one] using
      (Real.hasDerivAt_exp (u - 1 / 2)).comp u (h := fun x : ℝ => x - 1 / 2) hu
  have h := (h1.mul h2).mul h3
  unfold hP hP'
  exact h.congr_deriv (by simp only [Pi.mul_apply]; ring)

theorem continuous_hP' : Continuous hP' := by unfold hP'; fun_prop

theorem hBase_eq_hP {u : ℝ} (h0 : 0 ≤ u) (h2 : u ≤ 2) : hBase u = hP u := by
  unfold hBase hP; rw [if_pos ⟨h0, h2⟩]

theorem hP_one : hP 1 = Real.exp (1 / 2) := by unfold hP; norm_num

theorem hP_two : hP 2 = 0 := by unfold hP; norm_num

/-- `∫_ε^2 |h'| = 2h(1) - h(ε)` for `0 < ε ≤ 1`. -/
theorem integral_abs_hP' {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∫ u in ε..2, |hP' u| = 2 * Real.exp (1 / 2) - hP ε := by
  have hc : Continuous fun u => |hP' u| := continuous_hP'.abs
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  have hderiv : ∀ x ∈ Set.uIcc (0:ℝ) 3, HasDerivAt hP (hP' x) x := fun x _ => hasDerivAt_hP x
  have e1 : ∫ u in ε..1, |hP' u| = ∫ u in ε..1, hP' u := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hε1] at hu
    have hu0 : 0 ≤ u := le_trans hε0.le hu.1
    have : 0 ≤ hP' u := by
      unfold hP'
      have : 0 ≤ 1 - u := by linarith [hu.2]
      positivity
    exact abs_of_nonneg this
  have e2 : ∫ u in (1:ℝ)..2, |hP' u| = ∫ u in (1:ℝ)..2, -hP' u := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le (by norm_num)] at hu
    have : hP' u ≤ 0 := by
      unfold hP'
      have h1 : 0 ≤ Real.exp (u - 1 / 2) * u * (2 - u) ^ 2 := by
        have : 0 ≤ u := by linarith [hu.1]
        positivity
      have h2 : (1 - u) * (4 + u) ≤ 0 := by nlinarith [hu.1, hu.2]
      have : Real.exp (u - 1 / 2) * u * (2 - u) ^ 2 * (1 - u) * (4 + u) =
          (Real.exp (u - 1 / 2) * u * (2 - u) ^ 2) * ((1 - u) * (4 + u)) := by ring
      rw [this]; exact mul_nonpos_of_nonneg_of_nonpos h1 h2
    exact abs_of_nonpos this
  rw [e1, e2, intervalIntegral.integral_neg,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_hP x)
      (continuous_hP'.intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_hP x)
      (continuous_hP'.intervalIntegrable _ _), hP_one, hP_two]
  ring

theorem measurable_hBase : Measurable hBase := by
  unfold hBase
  exact Measurable.ite measurableSet_Icc (by fun_prop) measurable_const

theorem measurable_F (H : ℝ) : Measurable (F H) := by
  unfold F; fun_prop

theorem continuous_GH (H : ℝ) : Continuous (GH H) := by
  unfold GH
  exact continuous_iff_continuousAt.2 fun z =>
    ((continuous_sH H).integral_hasStrictDerivAt 0 z).hasDerivAt.continuousAt

theorem hasDerivAt_GH (H z : ℝ) : HasDerivAt (GH H) (sH H z) z := by
  unfold GH
  exact ((continuous_sH H).integral_hasStrictDerivAt 0 z).hasDerivAt

/-- Substitution `y = t/u`: `h_H(t) = ∫_0^∞ h(u) F_H(t/u) du/u`. -/
theorem hH_eq_u {H t : ℝ} (ht : 0 < t) :
    hH H t = ∫ u in Set.Ioi (0:ℝ), hBase u * F H (t / u) / u := by
  unfold hH
  rw [← integral_comp_rpow_Ioi (fun y => hBase (t / y) * F H y / y) (p := -1) (by norm_num)]
  set k : ℝ → ℝ := fun u => hBase u * F H (t / u) * t / u with hk
  have h1 : ∫ x in Set.Ioi (0:ℝ), (|(-1:ℝ)| * x ^ ((-1:ℝ) - 1)) •
      (fun y => hBase (t / y) * F H y / y) (x ^ (-1:ℝ)) = ∫ x in Set.Ioi (0:ℝ), k (t * x) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : (0:ℝ) < x := hx
    simp only [hk, smul_eq_mul]
    rw [Real.rpow_neg_one, show ((-1:ℝ) - 1) = -((2:ℕ):ℝ) by norm_num, Real.rpow_neg hx0.le,
      Real.rpow_natCast]
    have : t / (t * x) = x⁻¹ := by field_simp
    rw [this, div_inv_eq_mul]
    field_simp
    norm_num
  rw [h1, integral_comp_mul_left_Ioi k 0 ht, mul_zero, smul_eq_mul, ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  simp only [hk]
  field_simp

private theorem hP_boundary_bound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {Γ : ℝ → ℝ} (hΓc : ContinuousOn Γ (Set.uIcc ε 2))
    (hΓb : ∀ u, |Γ u| ≤ 3 / π) :
    |- (hP ε * Γ ε) - ∫ u in ε..2, hP' u * Γ u| ≤ 6 / π * Real.exp (1 / 2) := by
  have hPε : 0 ≤ hP ε := hP_nonneg_on ε (hε1.trans (by norm_num : (1 : ℝ) ≤ 2))
  have h1 : |hP ε * Γ ε| ≤ hP ε * (3 / π) := by
    rw [abs_mul, abs_of_nonneg hPε]; exact mul_le_mul_of_nonneg_left (hΓb ε) hPε
  have h2 : |∫ u in ε..2, hP' u * Γ u| ≤ 3 / π * (2 * Real.exp (1 / 2) - hP ε) := by
    refine (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans ?_
    rw [← integral_abs_hP' hε0 hε1, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by linarith)
      ((continuous_hP'.continuousOn.mul hΓc).abs.intervalIntegrable)
      ((continuous_hP'.abs.intervalIntegrable _ _).const_mul _) fun u _ => ?_
    rw [abs_mul, mul_comm (3 / π)]
    exact mul_le_mul_of_nonneg_left (hΓb u) (abs_nonneg _)
  have e : hP ε * (3 / π) + 3 / π * (2 * Real.exp (1 / 2) - hP ε) = 6 / π * Real.exp (1 / 2) := by
    ring
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

set_option maxHeartbeats 1000000 in
/-- **`|h_H(t)| ≤ 5Hε²/π + (6/π) e^{1/2}`** for `t > 0`, `0 < ε ≤ 1`: integration by parts against
`Γ(u) = -G_H(log(t/u))`, `|G_H| ≤ 3/π`, and the total variation `2e^{1/2}` of `h`. -/
theorem abs_hH_le_eps {H t ε : ℝ} (hHpos : 0 < H) (ht : 0 < t) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    |hH H t| ≤ 5 * H * ε ^ 2 / π + 6 / π * Real.exp (1 / 2) := by
  have hπ := Real.pi_pos
  set f : ℝ → ℝ := fun u => hBase u * F H (t / u) / u with hf
  have hmeas : Measurable f :=
    (measurable_hBase.mul ((measurable_F H).comp (measurable_const.div measurable_id))).div
      measurable_id
  have hfb : ∀ u, 0 ≤ u → |f u| ≤ 5 * H / π * u := by
    intro u hu
    rcases hu.eq_or_lt with h0 | hu0
    · subst h0; simp [hf]
    simp only [hf]
    rw [abs_div, abs_mul, abs_of_pos hu0, div_le_iff₀ hu0]
    calc |hBase u| * |F H (t / u)| ≤ 5 * u ^ 2 * (H / π) :=
          mul_le_mul (abs_hBase_le u) (abs_F_le hHpos.le _) (abs_nonneg _) (by positivity)
      _ = 5 * H / π * u * u := by ring
  have hint : ∀ a b : ℝ, 0 ≤ a → a ≤ b → IntervalIntegrable f volume a b := by
    intro a b ha hab
    refine (intervalIntegrable_const (c := 5 * H / π * b)).mono_fun' hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_uIoc).2 (Filter.Eventually.of_forall fun u hu => ?_)
    rw [Set.uIoc_of_le hab] at hu
    show ‖f u‖ ≤ 5 * H / π * b
    rw [Real.norm_eq_abs]
    refine (hfb u (ha.trans hu.1.le)).trans ?_
    exact mul_le_mul_of_nonneg_left hu.2 (by positivity)
  -- `h_H(t) = ∫_0^2 f`
  have h02 : hH H t = ∫ u in (0:ℝ)..2, f u := by
    rw [hH_eq_u ht, intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 2)]
    show ∫ u in Set.Ioi (0:ℝ), f u = ∫ u in Set.Ioc (0:ℝ) 2, f u
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume) (f := f)
      (measurableSet_Ioi : MeasurableSet (Set.Ioi (0:ℝ)))
      (Set.Ioc_subset_Ioi_self : Set.Ioc (0:ℝ) 2 ⊆ Set.Ioi 0) fun u hu => ?_)
    have h2 : 2 < u := by
      have := hu.2; simp only [Set.mem_Ioc, not_and, not_le] at this; exact this hu.1
    simp only [hf]; rw [hBase_eq_zero h2.le]; simp
  rw [h02, ← intervalIntegral.integral_add_adjacent_intervals (hint 0 ε le_rfl hε0.le)
    (hint ε 2 hε0.le (by linarith))]
  -- near part
  have hnear : |∫ u in (0:ℝ)..ε, f u| ≤ 5 * H * ε ^ 2 / π := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := ε)
      (C := 5 * H / π * ε) (f := f) (fun u hu => by
        rw [Set.uIoc_of_le hε0.le] at hu
        rw [Real.norm_eq_abs]
        exact (hfb u hu.1.le).trans (mul_le_mul_of_nonneg_left hu.2 (by positivity)))
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hε0] at h
    refine h.trans (le_of_eq ?_); ring
  -- far part: integration by parts
  set Γ : ℝ → ℝ := fun u => -GH H (Real.log t - Real.log u) with hΓ
  set g : ℝ → ℝ := fun u => sH H (Real.log t - Real.log u) / u with hg
  have hcongr : ∫ u in ε..2, f u = ∫ u in ε..2, hP u * g u := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ t := by
      rw [ae_iff]; simp [measure_singleton]
    filter_upwards [hne] with u hut hu
    rw [Set.uIoc_of_le (by linarith)] at hu
    have hu0 : 0 < u := lt_trans hε0 hu.1
    simp only [hf, hg]
    rw [hBase_eq_hP hu0.le hu.2, mul_div_assoc]
    congr 2
    have hlog : Real.log (t / u) ≠ 0 := by
      refine Real.log_ne_zero_of_pos_of_ne_one (by positivity) ?_
      intro h; apply hut; field_simp at h; linarith
    rw [← Real.log_div ht.ne' hu0.ne', sH_eq hHpos.ne' hlog]
    unfold F; ring
  have hΓc : ContinuousOn Γ (Set.uIcc ε 2) := by
    refine ContinuousOn.neg ((continuous_GH H).comp_continuousOn ?_)
    refine continuousOn_const.sub (Real.continuousOn_log.mono ?_)
    intro u hu; rw [Set.uIcc_of_le (by linarith)] at hu
    exact (ne_of_gt (lt_of_lt_of_le hε0 hu.1))
  have hgc : ContinuousOn g (Set.uIcc ε 2) := by
    refine ContinuousOn.div ((continuous_sH H).comp_continuousOn ?_) continuousOn_id ?_
    · refine continuousOn_const.sub (Real.continuousOn_log.mono ?_)
      intro u hu; rw [Set.uIcc_of_le (by linarith)] at hu
      exact (ne_of_gt (lt_of_lt_of_le hε0 hu.1))
    · intro u hu; rw [Set.uIcc_of_le (by linarith)] at hu
      exact (ne_of_gt (lt_of_lt_of_le hε0 hu.1))
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := hP) (u' := hP') (v := Γ) (v' := g) (a := ε) (b := 2)
    (by unfold hP; fun_prop) hΓc
    (fun x _ => hasDerivAt_hP x)
    (by
      intro x hx
      rw [min_eq_left (by linarith), max_eq_right (by linarith)] at hx
      have hx0 : 0 < x := lt_trans hε0 hx.1
      have hz : HasDerivAt (fun u => Real.log t - Real.log u) (-x⁻¹) x := by
        simpa using (Real.hasDerivAt_log hx0.ne').const_sub (Real.log t)
      have := ((hasDerivAt_GH H (Real.log t - Real.log x)).comp x hz).neg
      convert this using 1 <;> first | rfl |
        (show sH H (Real.log t - Real.log x) / x = _; field_simp))
    (continuous_hP'.intervalIntegrable _ _) hgc.intervalIntegrable
  have hfar : |∫ u in ε..2, f u| ≤ 6 / π * Real.exp (1 / 2) := by
    rw [hcongr, hibp, hP_two, zero_mul, zero_sub]
    exact hP_boundary_bound hε0 hε1 hΓc fun u => by
      show |-GH H (Real.log t - Real.log u)| ≤ 3 / π
      rw [abs_neg]
      exact GH_bound hHpos _
  rw [abs_le] at hnear hfar ⊢
  constructor <;> linarith [hnear.1, hnear.2, hfar.1, hfar.2]

/-- **`|h₂₀₀(t)| ≤ 3.15`** for `t ≥ 0`. -/
theorem abs_hH200_le {t : ℝ} (ht : 0 ≤ t) : |hH 200 t| ≤ 3.15 := by
  rcases ht.eq_or_lt with h0 | ht
  · subst h0
    have : hH 200 0 = 0 := by unfold hH; simp [hBase]
    rw [this, abs_zero]; norm_num
  refine (abs_hH_le_eps (H := 200) (ε := 1 / 1000) (by norm_num) ht (by norm_num) (by norm_num)).trans ?_
  have hπ : 3.1415 < π := Real.pi_gt_d4
  have he : Real.exp (1 / 2) < 1.64873 := by
    have h := Real.exp_one_lt_d9
    have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos (1 / 2)]
  have h1 : 5 * 200 * (1 / 1000 : ℝ) ^ 2 / π ≤ 0.001 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have h2 : 6 / π * Real.exp (1 / 2) ≤ 3.149 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
  linarith

/-- `|η₊(t)| ≤ 1.94` for `t ≥ 0` (cf. [H, (14.3)]: `1.079955`). -/
theorem abs_etaPlus_le_A {t : ℝ} (ht : 0 ≤ t) : |etaPlus t| ≤ 1.94 := by
  unfold etaPlus
  rw [abs_mul, abs_mul, abs_of_nonneg ht, abs_of_pos (Real.exp_pos _)]
  have h1 := abs_hH200_le ht
  have h2 := mul_exp_neg_sq_half_le t
  have e : -(1 / 2) * t ^ 2 = -t ^ 2 / 2 := by ring
  rw [e] at h2
  have h3 : 0 ≤ t * Real.exp (-t ^ 2 / 2) := by positivity
  calc |hH 200 t| * t * Real.exp (-t ^ 2 / 2) = |hH 200 t| * (t * Real.exp (-t ^ 2 / 2)) := by ring
    _ ≤ 3.15 * (1 / 1.625) := mul_le_mul h1 h2 h3 (by norm_num)
    _ ≤ 1.94 := by norm_num

/-- `t |η₊(t)| ≤ 2.32` for `t ≥ 0` (cf. [H, (14.24)]: `1.19073`). -/
theorem mul_abs_etaPlus_le_B {t : ℝ} (ht : 0 ≤ t) : t * |etaPlus t| ≤ 2.32 := by
  unfold etaPlus
  rw [abs_mul, abs_mul, abs_of_nonneg ht, abs_of_pos (Real.exp_pos _)]
  have h1 := abs_hH200_le ht
  have h2 := phi_le_two_div_e t
  unfold phi at h2
  have h3 : 0 ≤ t ^ 2 * Real.exp (-t ^ 2 / 2) := by positivity
  calc t * (|hH 200 t| * t * Real.exp (-t ^ 2 / 2)) = |hH 200 t| * (t ^ 2 * Real.exp (-t ^ 2 / 2)) := by
        ring
    _ ≤ 3.15 * 0.7358 := mul_le_mul h1 h2 h3 (by norm_num)
    _ ≤ 2.32 := by norm_num

end TernaryGoldbach.Helfgott


/- ===== TernaryGoldbach/MajorArcs/HHFourier.lean ===== -/

/-!
# `η₊ − η◦` in `L²`, via the Fourier transform in logarithmic coordinates

With `g(u) = h(eᵘ)`, `h_H(eᵘ) = ∫ g(u − v) sin(Hv)/(πv) dv` is `g` with its Fourier transform cut
off at `|ξ| ≤ H/2π`. Hence `‖g − g_H‖₂² = ∫_{|ξ| > H/2π} |ĝ|² ≤ ‖g'‖₂²/H²` and
`‖η₊ − η◦‖₂² ≤ sup(s³e^{−s²}) ‖g − g_H‖₂²` ([H, (A.23)] proves `≤ 274.86²/H⁷` by a finer analysis;
we only need a crude bound).

This file: `g`, `g'` and `‖g'‖₂² = ∫₀² t h'(t)² dt ≤ 19.5`.
-/

open Real MeasureTheory FourierTransform Set
open Complex (I)

namespace TernaryGoldbach.MajorArcs

open TernaryGoldbach.Helfgott (hBase hH F etaPlus sH hP hP' hasDerivAt_hP continuous_hP'
  hBase_eq_hP hP_two measurable_hBase)

/-- `h'`, extended by `0` beyond `2`. -/
noncomputable def hBd (t : ℝ) : ℝ := if t ≤ 2 then hP' t else 0

theorem hP'_two : hP' 2 = 0 := by unfold hP'; norm_num

theorem hBase_of_two_le {s : ℝ} (hs : 2 ≤ s) : hBase s = 0 := by
  unfold hBase
  split_ifs with hm
  · have : s = 2 := le_antisymm hm.2 hs
    subst this; norm_num
  · rfl

/-- `h` is differentiable on `(0, ∞)` (`C¹` across `t = 2`). -/
theorem hasDerivAt_hBase {t : ℝ} (ht : 0 < t) : HasDerivAt hBase (hBd t) t := by
  rcases lt_trichotomy t 2 with h | h | h
  · have : hBase =ᶠ[nhds t] hP := by
      filter_upwards [Ioo_mem_nhds ht h] with s hs using hBase_eq_hP hs.1.le hs.2.le
    rw [hBd, if_pos h.le]
    exact (hasDerivAt_hP t).congr_of_eventuallyEq this
  · subst h
    rw [hBd, if_pos le_rfl, hP'_two]
    have hl : HasDerivWithinAt hBase 0 (Iic 2) 2 := by
      have := (hasDerivAt_hP 2).hasDerivWithinAt (s := Iic 2)
      rw [hP'_two] at this
      refine this.congr_of_eventuallyEq ?_ (hBase_eq_hP (by norm_num) le_rfl)
      filter_upwards [inter_mem_nhdsWithin (Iic 2) (Ioi_mem_nhds (show (0:ℝ) < 2 by norm_num)),
        self_mem_nhdsWithin] with s hs hs'
      exact hBase_eq_hP hs.2.le hs'
    have hr : HasDerivWithinAt hBase 0 (Ici 2) 2 := by
      refine (hasDerivWithinAt_const (2:ℝ) (Ici 2) (0:ℝ)).congr_of_eventuallyEq ?_
        (hBase_of_two_le le_rfl)
      filter_upwards [self_mem_nhdsWithin] with s hs using hBase_of_two_le hs
    have := hl.union hr
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
  · have : hBase =ᶠ[nhds t] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds h] with s hs using hBase_of_two_le hs.le
    rw [hBd, if_neg (not_le.2 h)]
    exact (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq this

/-- `g(u) = h(eᵘ)`. -/
noncomputable def gL (u : ℝ) : ℝ := hBase (Real.exp u)

/-- `g'(u) = eᵘ h'(eᵘ)`. -/
noncomputable def gL' (u : ℝ) : ℝ := hBd (Real.exp u) * Real.exp u

theorem hasDerivAt_gL (u : ℝ) : HasDerivAt gL (gL' u) u :=
  (hasDerivAt_hBase (Real.exp_pos u)).comp u (Real.hasDerivAt_exp u)

theorem measurable_hBd : Measurable hBd := by
  unfold hBd; exact Measurable.ite measurableSet_Iic (by unfold hP'; fun_prop) measurable_const

theorem measurable_gL : Measurable gL := measurable_hBase.comp Real.measurable_exp
theorem measurable_gL' : Measurable gL' := (measurable_hBd.comp Real.measurable_exp).mul Real.measurable_exp

/-- Integrability on `(0, ∞)` of a function agreeing there with `1_{[0,2]} k`, `k` continuous. -/
theorem integrableOn_Ioi_of_eq_indicator {G k : ℝ → ℝ} (hk : Continuous k)
    (h : ∀ t, 0 < t → G t = (Icc (0 : ℝ) 2).indicator k t) : IntegrableOn G (Set.Ioi 0) := by
  have hi : Integrable ((Icc (0 : ℝ) 2).indicator k) :=
    (integrable_indicator_iff measurableSet_Icc).2 hk.integrableOn_Icc
  exact (hi.integrableOn (s := Set.Ioi 0)).congr_fun (fun t ht => (h t ht).symm) measurableSet_Ioi

theorem hBase_div_eq {t : ℝ} (ht : 0 < t) :
    hBase t / t = (Icc (0 : ℝ) 2).indicator (fun t => t * (2 - t) ^ 3 * Real.exp (t - 1 / 2)) t := by
  by_cases h2 : t ≤ 2
  · rw [indicator_of_mem (show t ∈ Icc (0:ℝ) 2 from ⟨ht.le, h2⟩), hBase_eq_hP ht.le h2]; unfold hP; field_simp
  · rw [indicator_of_notMem (fun (hm : t ∈ Icc (0 : ℝ) 2) => h2 hm.2), hBase_of_two_le (le_of_not_ge h2), zero_div]

theorem hBd_eq {t : ℝ} (ht : 0 < t) : hBd t = (Icc (0 : ℝ) 2).indicator hP' t := by
  by_cases h2 : t ≤ 2
  · rw [indicator_of_mem (show t ∈ Icc (0:ℝ) 2 from ⟨ht.le, h2⟩), hBd, if_pos h2]
  · rw [indicator_of_notMem (fun (hm : t ∈ Icc (0 : ℝ) 2) => h2 hm.2), hBd, if_neg h2]

theorem hBase_sq_div_eq {t : ℝ} (ht : 0 < t) :
    hBase t ^ 2 / t =
      (Icc (0 : ℝ) 2).indicator (fun t => t ^ 3 * (2 - t) ^ 6 * Real.exp (t - 1 / 2) ^ 2) t := by
  by_cases h2 : t ≤ 2
  · rw [indicator_of_mem (show t ∈ Icc (0:ℝ) 2 from ⟨ht.le, h2⟩), hBase_eq_hP ht.le h2]; unfold hP; field_simp
  · rw [indicator_of_notMem (fun (hm : t ∈ Icc (0 : ℝ) 2) => h2 hm.2), hBase_of_two_le (le_of_not_ge h2)]; simp

theorem mul_hBd_sq_eq {t : ℝ} (ht : 0 < t) :
    t * hBd t ^ 2 = (Icc (0 : ℝ) 2).indicator (fun t => t * hP' t ^ 2) t := by
  rw [hBd_eq ht]
  by_cases h2 : t ∈ Icc (0 : ℝ) 2
  · rw [indicator_of_mem h2, indicator_of_mem h2]
  · rw [indicator_of_notMem h2, indicator_of_notMem h2]; ring

theorem integrable_gL : Integrable gL := by
  have : gL = fun u => Real.exp u • (hBase (Real.exp u) / Real.exp u) := by
    ext u; rw [smul_eq_mul, gL]; field_simp
  rw [this]
  exact (integrable_comp_exp_book (fun t => hBase t / t)).2
    (integrableOn_Ioi_of_eq_indicator (by fun_prop) fun t ht => hBase_div_eq ht)

theorem integrable_gL' : Integrable gL' := by
  have : gL' = fun u => Real.exp u • hBd (Real.exp u) := by
    ext u; rw [smul_eq_mul, gL', mul_comm]
  rw [this, integrable_comp_exp_book]
  exact integrableOn_Ioi_of_eq_indicator continuous_hP' fun t ht => hBd_eq ht

theorem integrable_gL_sq : Integrable fun u => gL u ^ 2 := by
  have : (fun u => gL u ^ 2) = fun u => Real.exp u • (hBase (Real.exp u) ^ 2 / Real.exp u) := by
    ext u; rw [smul_eq_mul, gL]; field_simp
  rw [this]
  exact (integrable_comp_exp_book (fun t => hBase t ^ 2 / t)).2
    (integrableOn_Ioi_of_eq_indicator (by fun_prop) fun t ht => hBase_sq_div_eq ht)

theorem integrable_gL'_sq : Integrable fun u => gL' u ^ 2 := by
  have : (fun u => gL' u ^ 2) = fun u => Real.exp u • (Real.exp u * hBd (Real.exp u) ^ 2) := by
    ext u; rw [smul_eq_mul, gL']; ring
  rw [this]
  exact (integrable_comp_exp_book (fun t => t * hBd t ^ 2)).2
    (integrableOn_Ioi_of_eq_indicator (by unfold hP'; fun_prop) fun t ht => mul_hBd_sq_eq ht)

/-! ## `‖g'‖₂² ≤ 19.5` -/

theorem hasDerivAt_A1 (t : ℝ) :
    HasDerivAt (fun t : ℝ => (64 / 1 : ℝ) * t ^ 4 + (-896 / 5 : ℝ) * t ^ 5 + (584 / 3 : ℝ) * t ^ 6 + (-640 / 7 : ℝ) * t ^ 7 + (7 / 1 : ℝ) * t ^ 8 + (80 / 9 : ℝ) * t ^ 9 + (-23 / 10 : ℝ) * t ^ 10 + (-2 / 11 : ℝ) * t ^ 11 + (1 / 12 : ℝ) * t ^ 12)
      (t ^ 3 * (2 - t) ^ 4 * (1 - t) ^ 2 * (4 + t) ^ 2) t := by
  exact ((((((((((hasDerivAt_pow 4 t).const_mul (64 / 1 : ℝ)).add ((hasDerivAt_pow 5 t).const_mul (-896 / 5 : ℝ))).add ((hasDerivAt_pow 6 t).const_mul (584 / 3 : ℝ))).add ((hasDerivAt_pow 7 t).const_mul (-640 / 7 : ℝ))).add ((hasDerivAt_pow 8 t).const_mul (7 / 1 : ℝ))).add ((hasDerivAt_pow 9 t).const_mul (80 / 9 : ℝ))).add ((hasDerivAt_pow 10 t).const_mul (-23 / 10 : ℝ))).add ((hasDerivAt_pow 11 t).const_mul (-2 / 11 : ℝ))).add ((hasDerivAt_pow 12 t).const_mul (1 / 12 : ℝ))).congr_deriv
    (by push_cast; ring)

theorem integral_A1 {a b : ℝ} :
    ∫ t in a..b, t ^ 3 * (2 - t) ^ 4 * (1 - t) ^ 2 * (4 + t) ^ 2 =
      ((64 / 1 : ℝ) * b ^ 4 + (-896 / 5 : ℝ) * b ^ 5 + (584 / 3 : ℝ) * b ^ 6 + (-640 / 7 : ℝ) * b ^ 7 +
        (7 / 1 : ℝ) * b ^ 8 + (80 / 9 : ℝ) * b ^ 9 + (-23 / 10 : ℝ) * b ^ 10 + (-2 / 11 : ℝ) * b ^ 11 +
        (1 / 12 : ℝ) * b ^ 12) -
      ((64 / 1 : ℝ) * a ^ 4 + (-896 / 5 : ℝ) * a ^ 5 + (584 / 3 : ℝ) * a ^ 6 + (-640 / 7 : ℝ) * a ^ 7 +
        (7 / 1 : ℝ) * a ^ 8 + (80 / 9 : ℝ) * a ^ 9 + (-23 / 10 : ℝ) * a ^ 10 + (-2 / 11 : ℝ) * a ^ 11 +
        (1 / 12 : ℝ) * a ^ 12) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_A1 t)
    ((by fun_prop : Continuous fun t : ℝ => t ^ 3 * (2 - t) ^ 4 * (1 - t) ^ 2 * (4 + t) ^ 2).intervalIntegrable _ _)

theorem mul_hP'_sq_eq (t : ℝ) :
    t * hP' t ^ 2 = Real.exp (2 * t - 1) * (t ^ 3 * (2 - t) ^ 4 * (1 - t) ^ 2 * (4 + t) ^ 2) := by
  unfold hP'
  rw [show 2 * t - 1 = (t - 1 / 2) + (t - 1 / 2) by ring, Real.exp_add]; ring

theorem integral_mul_hP'_sq_le_piece {a b c : ℝ} (hab : a ≤ b) (h0 : 0 ≤ a)
    (hc : ∀ t ∈ Icc a b, Real.exp (2 * t - 1) ≤ c) :
    ∫ t in a..b, t * hP' t ^ 2 ≤ c * ∫ t in a..b, t ^ 3 * (2 - t) ^ 4 * (1 - t) ^ 2 * (4 + t) ^ 2 := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hab
    ((by unfold hP'; fun_prop : Continuous fun t => t * hP' t ^ 2).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun t : ℝ =>
      c * (t ^ 3 * (2 - t) ^ 4 * (1 - t) ^ 2 * (4 + t) ^ 2)).intervalIntegrable _ _) fun t ht => ?_
  rw [mul_hP'_sq_eq]
  have hp : 0 ≤ t ^ 3 * (2 - t) ^ 4 * (1 - t) ^ 2 * (4 + t) ^ 2 := by
    have : 0 ≤ t := le_trans h0 ht.1
    positivity
  exact mul_le_mul_of_nonneg_right (hc t ht) hp

/-- `∫₀² t h'(t)² dt ≤ 19.5` (true value `6.92…`). -/
theorem integral_mul_hP'_sq_le : ∫ t in (0:ℝ)..2, t * hP' t ^ 2 ≤ 19.5 := by
  have hc : Continuous fun t => t * hP' t ^ 2 := by unfold hP'; fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  have he1 : Real.exp 1 ≤ 2.7182818286 := Real.exp_one_lt_d9.le
  have he3 : Real.exp 3 ≤ 20.1 := by
    have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]; calc Real.exp 1 ^ 3 ≤ 2.7182818286 ^ 3 := by gcongr
      _ ≤ 20.1 := by norm_num
  have h1 := integral_mul_hP'_sq_le_piece (a := 0) (b := 1) (c := Real.exp 1) (by norm_num) le_rfl
    fun t ht => Real.exp_le_exp.2 (by linarith [ht.2])
  have h2 := integral_mul_hP'_sq_le_piece (a := 1) (b := 2) (c := Real.exp 3) (by norm_num)
    (by norm_num) fun t ht => Real.exp_le_exp.2 (by linarith [ht.2])
  rw [integral_A1] at h1 h2
  norm_num at h1 h2
  have he0 := Real.exp_pos 1
  nlinarith

/-- **`‖g'‖₂² ≤ 19.5`**. -/
theorem integral_gL'_sq_le : ∫ u, gL' u ^ 2 ≤ 19.5 := by
  have e1 : (fun u => gL' u ^ 2) = fun u => Real.exp u • (Real.exp u * hBd (Real.exp u) ^ 2) := by
    ext u; rw [smul_eq_mul, gL']; ring
  rw [e1, integral_comp_exp_book (fun t => t * hBd t ^ 2)]
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => mul_hBd_sq_eq ht)]
  rw [setIntegral_indicator measurableSet_Icc]
  have : Set.Ioi (0 : ℝ) ∩ Icc 0 2 = Set.Ioc 0 2 := by
    ext t; simp only [mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]; constructor
    · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, h1.le, h2⟩
  rw [this, ← intervalIntegral.integral_of_le (by norm_num)]
  exact integral_mul_hP'_sq_le

/-! ## `h_H(eᵘ) = ∫_{|ξ| ≤ H/2π} ĝ(ξ) e(ξu) dξ` -/

theorem ae_ne_zero_real : ∀ᵐ x : ℝ, x ≠ 0 := by
  rw [ae_iff]
  have : {a : ℝ | ¬a ≠ 0} = {0} := by ext a; simp
  rw [this]; exact measure_singleton 0

/-- `h_H(t) = ∫ g(log t − v) sin(Hv)/(πv) dv` (substitution `y = eᵛ`). -/
theorem hH_eq_conv {H t : ℝ} (hH0 : 0 < H) (ht : 0 < t) :
    hH H t = ∫ v, gL (Real.log t - v) * sH H v := by
  unfold hH
  have h := integral_comp_exp_book (fun y => hBase (t / y) * F H y / y)
  rw [← h]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [ae_ne_zero_real] with x hx
  rw [smul_eq_mul, gL, Real.exp_sub, Real.exp_log ht, TernaryGoldbach.Helfgott.sH_eq hH0.ne' hx]
  unfold F
  rw [Real.log_exp]
  have := Real.exp_pos x
  field_simp

/-- `sin(Hv)/(πv) = ∫_{−H/2π}^{H/2π} e(ξv) dξ`. -/
theorem sH_eq_integral {H v : ℝ} (hH0 : 0 < H) (hv : v ≠ 0) :
    (sH H v : ℂ) = ∫ ξ in Icc (-(H / (2 * π))) (H / (2 * π)), Complex.exp (↑(2 * π * ξ * v) * I) := by
  have hπ := Real.pi_pos
  have ha : -(H / (2 * π)) ≤ H / (2 * π) := by
    have : 0 ≤ H / (2 * π) := by positivity
    linarith
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha]
  have hc : (2 * π * v * I : ℂ) ≠ 0 := by
    have : (2 * π * v : ℂ) ≠ 0 := by
      have : (2 * π * v : ℝ) ≠ 0 := by positivity
      exact_mod_cast this
    exact mul_ne_zero this Complex.I_ne_zero
  have e0 : (fun ξ : ℝ => Complex.exp (↑(2 * π * ξ * v) * I)) =
      fun ξ : ℝ => Complex.exp ((2 * π * v * I) * ξ) := by
    ext ξ; push_cast; ring_nf
  rw [e0, integral_exp_mul_complex hc, TernaryGoldbach.Helfgott.sH_eq hH0.ne' hv]
  have e1 : (2 * π * v * I : ℂ) * ↑(H / (2 * π)) = ↑(H * v) * I := by
    push_cast; field_simp
  have e2 : (2 * π * v * I : ℂ) * ↑(-(H / (2 * π))) = (-(↑(H * v) : ℂ)) * I := by
    push_cast; field_simp
  rw [e1, e2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
    ← Complex.ofReal_sin]
  push_cast
  field_simp
  ring

/-- `g` as a complex function. -/
noncomputable def gC (u : ℝ) : ℂ := (gL u : ℂ)

theorem integral_shift_char (L ξ : ℝ) :
    ∫ v, (gL (L - v) : ℂ) * Complex.exp (↑(2 * π * ξ * v) * I) =
      Complex.exp (↑(2 * π * ξ * L) * I) * 𝓕 gC ξ := by
  have h1 : (fun v : ℝ => (gL (L - v) : ℂ) * Complex.exp (↑(2 * π * ξ * v) * I)) =
      fun v => (fun u : ℝ => (gL u : ℂ) * Complex.exp (↑(2 * π * ξ * (L - u)) * I)) (L - v) := by
    ext v; simp only [sub_sub_cancel]
  rw [h1, integral_sub_left_eq_self
      (fun u : ℝ => (gL u : ℂ) * Complex.exp (↑(2 * π * ξ * (L - u)) * I)) volume L,
    Real.fourier_real_eq_integral_exp_smul, ← MeasureTheory.integral_const_mul]
  congr 1; ext u
  rw [smul_eq_mul, gC, mul_comm (gL u : ℂ), ← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- **Fubini**: `h_H(t) = ∫_{|ξ| ≤ H/2π} e(ξ log t) ĝ(ξ) dξ`. -/
theorem hH_eq_fourier {H t : ℝ} (hH0 : 0 < H) (ht : 0 < t) :
    (hH H t : ℂ) = ∫ ξ in Icc (-(H / (2 * π))) (H / (2 * π)),
      Complex.exp (↑(2 * π * ξ * Real.log t) * I) * 𝓕 gC ξ := by
  set a := H / (2 * π)
  set L := Real.log t
  rw [hH_eq_conv hH0 ht, ← integral_complex_ofReal]
  have step1 : ∫ v, ((gL (L - v) * sH H v : ℝ) : ℂ) =
      ∫ v, ∫ ξ in Icc (-a) a, (gL (L - v) : ℂ) * Complex.exp (↑(2 * π * ξ * v) * I) := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [ae_ne_zero_real] with v hv
    rw [MeasureTheory.integral_const_mul, ← sH_eq_integral hH0 hv]; push_cast; ring
  rw [step1, integral_integral_swap]
  · exact setIntegral_congr_fun measurableSet_Icc fun ξ _ => integral_shift_char L ξ
  · have hg : Integrable (fun v => ‖gL (L - v)‖) := (integrable_gL.comp_sub_left L).norm
    have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Icc (-a) a)) := integrable_const 1
    refine Integrable.mono' (hg.mul_prod h1) ?_ (Filter.Eventually.of_forall fun p => ?_)
    · refine Measurable.aestronglyMeasurable ?_
      exact (Complex.measurable_ofReal.comp (measurable_gL.comp (measurable_const.sub measurable_fst))).mul
        (by fun_prop)
    · rcases p with ⟨v, ξ⟩
      simp only [Function.uncurry_apply_pair, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real]
      exact le_rfl

/-- The cut-off `ĝ · 1_{[−H/2π, H/2π]}`. -/
noncomputable def Kc (H : ℝ) (ξ : ℝ) : ℂ := (Icc (-(H / (2 * π))) (H / (2 * π))).indicator (𝓕 gC) ξ

/-- `h_H(t) = (ĝ·1_{[−H/2π,H/2π]})^(−log t)`. -/
theorem hH_eq_fourier_K {H t : ℝ} (hH0 : 0 < H) (ht : 0 < t) :
    (hH H t : ℂ) = 𝓕 (Kc H) (-Real.log t) := by
  have hK : Kc H = (Icc (-(H / (2 * π))) (H / (2 * π))).indicator (𝓕 gC) := rfl
  rw [hH_eq_fourier hH0 ht, Real.fourier_real_eq_integral_exp_smul, hK,
    ← MeasureTheory.integral_indicator measurableSet_Icc]
  congr 1; ext ξ
  by_cases h : ξ ∈ Icc (-(H / (2 * π))) (H / (2 * π))
  · rw [indicator_of_mem h, indicator_of_mem h, smul_eq_mul]
    congr 3; push_cast; ring
  · rw [indicator_of_notMem h, indicator_of_notMem h, smul_zero]

/-! ## `‖g − g_H‖₂² = ∫_{|ξ| > H/2π} |ĝ|² ≤ ‖g'‖₂²/H²` -/

theorem integrable_gC : Integrable gC := integrable_gL.ofReal

theorem memLp_gC : MemLp gC 2 := by
  refine (memLp_two_iff_integrable_sq_norm integrable_gC.aestronglyMeasurable).2 ?_
  have : (fun u => ‖gC u‖ ^ 2) = fun u => gL u ^ 2 := by
    ext u; rw [gC, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [this]; exact integrable_gL_sq

theorem continuous_fourier_gC : Continuous (𝓕 gC) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by fun_prop) integrable_gC

theorem integrable_Kc (H : ℝ) : Integrable (Kc H) :=
  (integrable_indicator_iff measurableSet_Icc).2 continuous_fourier_gC.integrableOn_Icc

theorem memLp_Kc (H : ℝ) : MemLp (Kc H) 2 := by
  have hK : Kc H = (Icc (-(H / (2 * π))) (H / (2 * π))).indicator (𝓕 gC) := rfl
  rw [hK, memLp_indicator_iff_restrict (μ := volume) measurableSet_Icc]
  exact MemLp.of_bound (μ := volume.restrict (Icc (-(H / (2 * π))) (H / (2 * π))))
    continuous_fourier_gC.aestronglyMeasurable (∫ u, ‖gC u‖)
    (Filter.Eventually.of_forall fun ξ => VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume (innerₗ ℝ) gC ξ)

theorem memLp_gH (H : ℝ) : MemLp (fun u => 𝓕 (Kc H) (-u)) 2 :=
  (TernaryGoldbach.memLp_fourier (integrable_Kc H) (memLp_Kc H)).comp_measurePreserving
    (Measure.measurePreserving_neg (volume : Measure ℝ))

theorem norm_sq_Kc (H ξ : ℝ) :
    ‖Kc H ξ‖ ^ 2 = (Icc (-(H / (2 * π))) (H / (2 * π))).indicator (fun ξ => ‖𝓕 gC ξ‖ ^ 2) ξ := by
  have hK : Kc H = (Icc (-(H / (2 * π))) (H / (2 * π))).indicator (𝓕 gC) := rfl
  rw [hK]
  by_cases h : ξ ∈ Icc (-(H / (2 * π))) (H / (2 * π))
  · rw [indicator_of_mem h, indicator_of_mem h]
  · rw [indicator_of_notMem h, indicator_of_notMem h]; simp

/-- The cross term `∫ g(u) conj(g_H(u)) du = ∫ conj(K(ξ)) ĝ(ξ) dξ`. -/
theorem integral_cross (H : ℝ) :
    ∫ u, gC u * (starRingEnd ℂ) (𝓕 (Kc H) (-u)) =
      ∫ ξ, (starRingEnd ℂ) (Kc H ξ) * 𝓕 gC ξ := by
  have e1 : ∀ u, (starRingEnd ℂ) (𝓕 (Kc H) (-u)) =
      ∫ ξ, Complex.exp (↑(-2 * π * u * ξ) * I) * (starRingEnd ℂ) (Kc H ξ) := by
    intro u
    rw [Real.fourier_real_eq_integral_exp_smul, ← integral_conj]
    congr 1; ext ξ
    rw [smul_eq_mul, map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 2; push_cast; ring
  simp_rw [e1, ← MeasureTheory.integral_const_mul]
  rw [integral_integral_swap]
  · congr 1; ext ξ
    rw [Real.fourier_real_eq_integral_exp_smul, ← MeasureTheory.integral_const_mul]
    congr 1; ext u; rw [smul_eq_mul]; ring
  · refine Integrable.mono' (integrable_gC.norm.mul_prod (integrable_Kc H).norm) ?_
      (Filter.Eventually.of_forall fun p => ?_)
    · have hK : Measurable (Kc H) :=
        continuous_fourier_gC.measurable.indicator measurableSet_Icc
      refine Measurable.aestronglyMeasurable ?_
      exact (Complex.measurable_ofReal.comp (measurable_gL.comp measurable_fst)).mul
        ((by fun_prop : Measurable fun p : ℝ × ℝ => Complex.exp (↑(-2 * π * p.1 * p.2) * I)).mul
          (Complex.continuous_conj.measurable.comp (hK.comp measurable_snd)))
    · rcases p with ⟨u, ξ⟩
      simp only [Function.uncurry_apply_pair, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
        Complex.norm_conj]
      exact le_rfl

theorem continuous_fourier_Kc (H : ℝ) : Continuous (𝓕 (Kc H)) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by fun_prop) (integrable_Kc H)

/-- **`‖g − g_H‖₂² = ∫_{|ξ| > H/2π} |ĝ|²`** (Plancherel for `g` and for `ĝ·1`, and the cross term). -/
theorem integral_norm_sq_gC_sub (H : ℝ) :
    ∫ u, ‖gC u - 𝓕 (Kc H) (-u)‖ ^ 2 =
      ∫ ξ in (Icc (-(H / (2 * π))) (H / (2 * π)))ᶜ, ‖𝓕 gC ξ‖ ^ 2 := by
  set S := Icc (-(H / (2 * π))) (H / (2 * π)) with hS
  have hA : Integrable fun u => ‖gC u‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm memLp_gC.aestronglyMeasurable).1 memLp_gC
  have hB : Integrable fun u => ‖𝓕 (Kc H) (-u)‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm (memLp_gH H).aestronglyMeasurable).1 (memLp_gH H)
  have hCi : Integrable fun u => gC u * (starRingEnd ℂ) (𝓕 (Kc H) (-u)) := by
    refine Integrable.mono' ((hA.add hB).div_const 2) ?_ (Filter.Eventually.of_forall fun u => ?_)
    · exact integrable_gC.aestronglyMeasurable.mul
        (Complex.continuous_conj.comp ((continuous_fourier_Kc H).comp continuous_neg)).aestronglyMeasurable
    · show ‖gC u * (starRingEnd ℂ) (𝓕 (Kc H) (-u))‖ ≤ (‖gC u‖ ^ 2 + ‖𝓕 (Kc H) (-u)‖ ^ 2) / 2
      rw [norm_mul, Complex.norm_conj]
      nlinarith [sq_nonneg (‖gC u‖ - ‖𝓕 (Kc H) (-u)‖)]
  have hpt : ∀ u, ‖gC u - 𝓕 (Kc H) (-u)‖ ^ 2 = ‖gC u‖ ^ 2 + ‖𝓕 (Kc H) (-u)‖ ^ 2 -
      2 * (gC u * (starRingEnd ℂ) (𝓕 (Kc H) (-u))).re := by
    intro u; rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub]
  simp_rw [hpt]
  have hAB : Integrable fun u => ‖gC u‖ ^ 2 + ‖𝓕 (Kc H) (-u)‖ ^ 2 := hA.add hB
  have hC2 : Integrable fun u => 2 * (gC u * (starRingEnd ℂ) (𝓕 (Kc H) (-u))).re :=
    hCi.re.const_mul 2
  have hre : ∫ u, (gC u * (starRingEnd ℂ) (𝓕 (Kc H) (-u))).re =
      (∫ u, gC u * (starRingEnd ℂ) (𝓕 (Kc H) (-u))).re := integral_re hCi
  rw [integral_sub hAB hC2, integral_add hA hB, MeasureTheory.integral_const_mul, hre]
  have hFgC := TernaryGoldbach.memLp_fourier integrable_gC memLp_gC
  have hFint : Integrable fun ξ => ‖𝓕 gC ξ‖ ^ 2 := (memLp_two_iff_integrable_sq_norm hFgC.aestronglyMeasurable).1 hFgC
  have eA : ∫ u, ‖gC u‖ ^ 2 = ∫ ξ, ‖𝓕 gC ξ‖ ^ 2 :=
    (TernaryGoldbach.integral_norm_sq_fourier integrable_gC memLp_gC).symm
  have eB : ∫ u, ‖𝓕 (Kc H) (-u)‖ ^ 2 = ∫ ξ in S, ‖𝓕 gC ξ‖ ^ 2 := by
    rw [integral_neg_eq_self (fun w => ‖𝓕 (Kc H) w‖ ^ 2) volume,
      TernaryGoldbach.integral_norm_sq_fourier (integrable_Kc H) (memLp_Kc H)]
    simp_rw [norm_sq_Kc]
    rw [MeasureTheory.integral_indicator measurableSet_Icc]
  have eC : (∫ u, gC u * (starRingEnd ℂ) (𝓕 (Kc H) (-u))).re = ∫ ξ in S, ‖𝓕 gC ξ‖ ^ 2 := by
    rw [integral_cross]
    have : (fun ξ => (starRingEnd ℂ) (Kc H ξ) * 𝓕 gC ξ) =
        fun ξ => ((S.indicator (fun ξ => ‖𝓕 gC ξ‖ ^ 2) ξ : ℝ) : ℂ) := by
      ext ξ
      have hK : Kc H = S.indicator (𝓕 gC) := rfl
      rw [hK]
      by_cases h : ξ ∈ S
      · rw [indicator_of_mem h, indicator_of_mem h, Complex.conj_mul']; push_cast; ring
      · rw [indicator_of_notMem h, indicator_of_notMem h]; simp
    rw [this, integral_complex_ofReal, Complex.ofReal_re, MeasureTheory.integral_indicator measurableSet_Icc]
  rw [eA, eB, eC]
  have := integral_add_compl (s := S) measurableSet_Icc hFint
  linarith

theorem differentiable_gC : Differentiable ℝ gC :=
  fun u => ((hasDerivAt_gL u).ofReal_comp).differentiableAt

theorem deriv_gC : deriv gC = fun u => (gL' u : ℂ) := by
  ext u; exact ((hasDerivAt_gL u).ofReal_comp).deriv

/-- **`∫_{|ξ| > H/2π} |ĝ|² ≤ ‖g'‖₂²/H² ≤ 19.5/H²`**. -/
theorem tail_fourier_gC_le {H : ℝ} (hH0 : 0 < H) :
    ∫ ξ in (Icc (-(H / (2 * π))) (H / (2 * π)))ᶜ, ‖𝓕 gC ξ‖ ^ 2 ≤ 19.5 / H ^ 2 := by
  set S := Icc (-(H / (2 * π))) (H / (2 * π)) with hS
  have hπ := Real.pi_pos
  set g'C : ℝ → ℂ := fun u => (gL' u : ℂ) with hg'C
  have hint' : Integrable g'C := integrable_gL'.ofReal
  have hL2' : MemLp g'C 2 := by
    refine (memLp_two_iff_integrable_sq_norm hint'.aestronglyMeasurable).2 ?_
    have : (fun u => ‖g'C u‖ ^ 2) = fun u => gL' u ^ 2 := by
      ext u; rw [hg'C, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [this]; exact integrable_gL'_sq
  have hfd := Real.fourier_deriv integrable_gC differentiable_gC (by rw [deriv_gC]; exact hint')
  rw [deriv_gC] at hfd
  have hF' := TernaryGoldbach.memLp_fourier hint' hL2'
  have hint2 : Integrable fun ξ => ‖𝓕 g'C ξ‖ ^ 2 := (memLp_two_iff_integrable_sq_norm hF'.aestronglyMeasurable).1 hF'
  have hpl := TernaryGoldbach.integral_norm_sq_fourier hint' hL2'
  have hle : ∀ ξ ∈ Sᶜ, ‖𝓕 gC ξ‖ ^ 2 ≤ ‖𝓕 g'C ξ‖ ^ 2 / H ^ 2 := by
    intro ξ hξ
    have h1 : H ≤ 2 * π * |ξ| := by
      simp only [hS, mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hξ
      have : H / (2 * π) ≤ |ξ| := by
        rcases hξ with h | h
        · have h0 : 0 ≤ H / (2 * π) := by positivity
          have hneg : ξ < 0 := by linarith
          rw [abs_of_neg hneg]; linarith
        · exact h.le.trans (le_abs_self ξ)
      rw [div_le_iff₀ (by positivity)] at this; linarith
    have e : 𝓕 g'C ξ = (2 * π * I * ξ) • 𝓕 gC ξ := congrFun hfd ξ
    rw [e, smul_eq_mul, norm_mul, mul_pow, le_div_iff₀ (by positivity)]
    have hn : ‖(2 * π * I * ξ : ℂ)‖ = 2 * π * |ξ| := by
      rw [show (2 * π * I * ξ : ℂ) = ((2 * π * ξ : ℝ) : ℂ) * I by push_cast; ring, norm_mul,
        Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos hπ]
      norm_num
    rw [hn]
    have : H ^ 2 ≤ (2 * π * |ξ|) ^ 2 := pow_le_pow_left₀ hH0.le h1 2
    nlinarith [sq_nonneg ‖𝓕 gC ξ‖]
  have hmeas : MeasurableSet Sᶜ := measurableSet_Icc.compl
  calc ∫ ξ in Sᶜ, ‖𝓕 gC ξ‖ ^ 2 ≤ ∫ ξ in Sᶜ, ‖𝓕 g'C ξ‖ ^ 2 / H ^ 2 :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => by positivity)
          (hint2.div_const _).integrableOn ((ae_restrict_iff' hmeas).2 (Filter.Eventually.of_forall hle))
    _ ≤ ∫ ξ, ‖𝓕 g'C ξ‖ ^ 2 / H ^ 2 :=
        setIntegral_le_integral (hint2.div_const _) (Filter.Eventually.of_forall fun _ => by positivity)
    _ = (∫ u, ‖g'C u‖ ^ 2) / H ^ 2 := by rw [MeasureTheory.integral_div, hpl]
    _ ≤ 19.5 / H ^ 2 := by
        gcongr
        have : (fun u => ‖g'C u‖ ^ 2) = fun u => gL' u ^ 2 := by
          ext u; rw [hg'C, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        rw [this]; exact integral_gL'_sq_le

/-! ## `‖η₊ − η◦‖₂² ≤ 19.5/(2·200²)` and regularity of `η₊`, `η◦` -/

theorem hH_of_neg {H t : ℝ} (ht : t < 0) : hH H t = 0 := by
  unfold hH
  refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
  have hy0 : (0 : ℝ) < y := hy
  have : t / y < 0 := div_neg_of_neg_of_pos ht hy0
  have h0 : hBase (t / y) = 0 := by
    unfold hBase; apply if_neg; intro h; linarith [h.1]
  rw [h0]; ring

theorem etaPlus_of_nonpos {t : ℝ} (ht : t ≤ 0) : etaPlus t = 0 := by
  rcases ht.lt_or_eq with h | h
  · rw [etaPlus, hH_of_neg h]; ring
  · rw [etaPlus, h]; ring

theorem etaO_of_nonpos {t : ℝ} (ht : t ≤ 0) : etaO t = 0 := by
  rcases ht.lt_or_eq with h | h
  · rw [etaO, indicator_of_notMem]; intro hm; linarith [hm.1]
  · rw [etaO, h, indicator_of_mem (by norm_num : (0:ℝ) ∈ Icc (0:ℝ) 2), P0_zero]

theorem etaO_eq {t : ℝ} (ht : 0 < t) : etaO t = hBase t * t * Real.exp (-t ^ 2 / 2) := by
  by_cases h2 : t ≤ 2
  · rw [etaO, indicator_of_mem (show t ∈ Icc (0:ℝ) 2 from ⟨ht.le, h2⟩), hBase_eq_hP ht.le h2]
    unfold P0 hP
    rw [show -(t - 1) ^ 2 / 2 = (t - 1 / 2) + (-t ^ 2 / 2) by ring, Real.exp_add]; ring
  · rw [etaO, indicator_of_notMem (fun (hm : t ∈ Icc (0 : ℝ) 2) => h2 hm.2), hBase_of_two_le (le_of_not_ge h2)]; ring

theorem cube_mul_exp_neg_sq_le {s : ℝ} (_hs : 0 ≤ s) : s ^ 3 * Real.exp (-s ^ 2) ≤ 1 / 2 := by
  have h := Real.sum_le_exp_of_nonneg (sq_nonneg s) 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
    Nat.cast_ofNat, Nat.succ_eq_add_one, Nat.reduceAdd, Nat.reduceMul, pow_zero, pow_one,
    zero_add, div_one] at h
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  nlinarith [mul_nonneg (sq_nonneg (s ^ 2 - 2)) (by positivity : (0:ℝ) ≤ s ^ 2 + 1),
    sq_nonneg (s - s ^ 2)]

/-- **[H, (A.23)]-type bound** (crude): `‖η₊ − η◦‖₂² ≤ 19.5/(2·200²)`. -/
theorem integral_sq_etaPlus_sub_etaO_le :
    ∫ t, (etaPlus t - etaO t) ^ 2 ≤ 19.5 / 2 / 200 ^ 2 := by
  have hz : ∀ t ∉ Set.Ioi (0:ℝ), (etaPlus t - etaO t) ^ 2 = 0 := fun t ht => by
    rw [etaPlus_of_nonpos (not_lt.1 ht), etaO_of_nonpos (not_lt.1 ht)]; ring
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    ← integral_comp_exp_book (fun t => (etaPlus t - etaO t) ^ 2)]
  have hpt : ∀ u, Real.exp u • (etaPlus (Real.exp u) - etaO (Real.exp u)) ^ 2 =
      ‖gC u - 𝓕 (Kc 200) (-u)‖ ^ 2 * (Real.exp u ^ 3 * Real.exp (-(Real.exp u) ^ 2)) := by
    intro u
    have he := Real.exp_pos u
    have hK := hH_eq_fourier_K (H := 200) (by norm_num) he
    rw [Real.log_exp] at hK
    rw [← hK, gC, gL, smul_eq_mul, etaPlus, etaO_eq he, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, sq_abs,
      show -(Real.exp u) ^ 2 = (-(Real.exp u) ^ 2 / 2) + (-(Real.exp u) ^ 2 / 2) by ring, Real.exp_add]
    ring
  simp_rw [hpt]
  have hL2 := memLp_gC.sub (memLp_gH 200)
  have hint : Integrable fun u => ‖gC u - 𝓕 (Kc 200) (-u)‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm hL2.aestronglyMeasurable).1 hL2
  calc ∫ u, ‖gC u - 𝓕 (Kc 200) (-u)‖ ^ 2 * (Real.exp u ^ 3 * Real.exp (-(Real.exp u) ^ 2))
      ≤ ∫ u, ‖gC u - 𝓕 (Kc 200) (-u)‖ ^ 2 * (1 / 2) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun u => by positivity)
          (hint.mul_const _) (Filter.Eventually.of_forall fun u =>
            mul_le_mul_of_nonneg_left (cube_mul_exp_neg_sq_le (Real.exp_pos u).le) (sq_nonneg _))
    _ = (∫ u, ‖gC u - 𝓕 (Kc 200) (-u)‖ ^ 2) * (1 / 2) := MeasureTheory.integral_mul_const _ _
    _ ≤ 19.5 / 2 / 200 ^ 2 := by
        rw [integral_norm_sq_gC_sub]
        have := tail_fourier_gC_le (H := 200) (by norm_num)
        linarith

theorem etaPlus_eq_indicator (t : ℝ) :
    etaPlus t = (Set.Ioi 0).indicator
      (fun t => (𝓕 (Kc 200) (-Real.log t)).re * t * Real.exp (-t ^ 2 / 2)) t := by
  by_cases ht : 0 < t
  · rw [indicator_of_mem (show t ∈ Set.Ioi (0:ℝ) from ht), ← hH_eq_fourier_K (by norm_num) ht,
      Complex.ofReal_re, etaPlus]
  · rw [indicator_of_notMem (show t ∉ Set.Ioi (0:ℝ) from ht), etaPlus_of_nonpos (not_lt.1 ht)]

theorem measurable_etaPlus : Measurable etaPlus := by
  have : etaPlus = (Set.Ioi 0).indicator
      (fun t => (𝓕 (Kc 200) (-Real.log t)).re * t * Real.exp (-t ^ 2 / 2)) := funext etaPlus_eq_indicator
  rw [this]
  refine Measurable.indicator ?_ measurableSet_Ioi
  exact ((Complex.measurable_re.comp ((continuous_fourier_Kc 200).measurable.comp
    (measurable_neg.comp Real.measurable_log))).mul measurable_id).mul (by fun_prop)

theorem abs_etaPlus_le_gauss (t : ℝ) : |etaPlus t| ≤ 3.15 * |t * Real.exp (-(1 / 2) * t ^ 2)| := by
  rcases le_or_gt t 0 with ht | ht
  · rw [etaPlus_of_nonpos ht, abs_zero]; positivity
  · rw [etaPlus, abs_mul, abs_mul, show -(1 / 2) * t ^ 2 = -t ^ 2 / 2 by ring, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (TernaryGoldbach.Helfgott.abs_hH200_le ht.le) (abs_nonneg _))
      (abs_nonneg _)

theorem integrable_etaPlus : Integrable etaPlus :=
  Integrable.mono' ((integrable_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).norm.const_mul 3.15)
    measurable_etaPlus.aestronglyMeasurable (Filter.Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact abs_etaPlus_le_gauss t)

theorem memLp_etaPlus : MemLp etaPlus 2 := by
  refine (memLp_two_iff_integrable_sq_norm measurable_etaPlus.aestronglyMeasurable).2 ?_
  refine Integrable.mono' (integrable_etaPlus.norm.const_mul 1.94)
    (measurable_etaPlus.norm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs, sq]
  have h1 : |etaPlus t| ≤ 1.94 := by
    rcases le_or_gt t 0 with ht | ht
    · rw [etaPlus_of_nonpos ht, abs_zero]; norm_num
    · exact TernaryGoldbach.Helfgott.abs_etaPlus_le_A ht.le
  exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)

theorem measurable_etaO : Measurable etaO := continuous_P0.measurable.indicator measurableSet_Icc

theorem integrable_etaO : Integrable etaO :=
  (integrable_indicator_iff measurableSet_Icc).2 continuous_P0.integrableOn_Icc

theorem memLp_etaO : MemLp etaO 2 := by
  have hK : etaO = (Icc (0 : ℝ) 2).indicator P0 := rfl
  rw [hK, memLp_indicator_iff_restrict (μ := volume) measurableSet_Icc]
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 2)).exists_bound_of_continuousOn
    continuous_P0.continuousOn
  exact MemLp.of_bound (μ := volume.restrict (Icc (0 : ℝ) 2)) continuous_P0.aestronglyMeasurable C
    ((ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall hC))

end TernaryGoldbach.MajorArcs


/- ===== TernaryGoldbach/MajorArcs/HHFourier2.lean ===== -/

/-!
# A sharper `‖η₊ − η◦‖₂` via `g''`

`h` is `C²` on `(0, ∞)` (`h'' = 0` at `t = 2` too), so `g(u) = h(eᵘ)` has `g'' ∈ L¹ ∩ L²` and
`∫_{|ξ| > H/2π} |ĝ|² ≤ ‖g''‖₂²/H⁴` with `‖g''‖₂² = ∫₀² t (t h''(t) + h'(t))² dt ≤ 368` (true value `142.6…`).
Hence `‖η₊ − η◦‖₂² ≤ 368/(2·200⁴) ≤ 1.15·10⁻⁷` (`‖η₊ − η◦‖₂ ≤ 3.4·10⁻⁴`; [H, (14.5)]: `2.43·10⁻⁶`).
-/

open Real MeasureTheory FourierTransform Set
open Complex (I)

namespace TernaryGoldbach.MajorArcs

open TernaryGoldbach.Helfgott (hBase hH etaPlus hP hP' hasDerivAt_hP continuous_hP' hBase_eq_hP)

/-- `p(t) = t(2 − t)²(1 − t)(4 + t)`, so `h'(t) = e^{t−1/2} p(t)`. -/
noncomputable def pP (t : ℝ) : ℝ := t * (2 - t) ^ 2 * (1 - t) * (4 + t)

noncomputable def pP' (t : ℝ) : ℝ := -5 * t ^ 4 + 4 * t ^ 3 + 36 * t ^ 2 - 56 * t + 16

/-- `h''(t) = e^{t−1/2} (p(t) + p'(t))`. -/
noncomputable def hP'' (t : ℝ) : ℝ := Real.exp (t - 1 / 2) * (pP t + pP' t)

theorem hasDerivAt_pP (t : ℝ) : HasDerivAt pP (pP' t) t := by
  have h : pP = fun t : ℝ => (-1 : ℝ) * t ^ 5 + 1 * t ^ 4 + 12 * t ^ 3 + (-28) * t ^ 2 + 16 * t ^ 1 := by
    ext t; unfold pP; ring
  rw [h]
  exact (((((hasDerivAt_pow 5 t).const_mul (-1 : ℝ)).add ((hasDerivAt_pow 4 t).const_mul (1 : ℝ))).add
    ((hasDerivAt_pow 3 t).const_mul (12 : ℝ))).add ((hasDerivAt_pow 2 t).const_mul (-28 : ℝ))).add
    ((hasDerivAt_pow 1 t).const_mul (16 : ℝ)) |>.congr_deriv (by unfold pP'; push_cast; ring)

theorem hP'_eq (t : ℝ) : hP' t = Real.exp (t - 1 / 2) * pP t := by unfold hP' pP; ring

theorem hasDerivAt_hP' (t : ℝ) : HasDerivAt hP' (hP'' t) t := by
  have he : HasDerivAt (fun t : ℝ => Real.exp (t - 1 / 2)) (Real.exp (t - 1 / 2)) t :=
    ((hasDerivAt_id' t).sub_const (1 / 2)).exp.congr_deriv (by ring)
  have : hP' = fun t => Real.exp (t - 1 / 2) * pP t := funext hP'_eq
  rw [this]
  exact (he.mul (hasDerivAt_pP t)).congr_deriv (by unfold hP''; ring)

theorem hP''_two : hP'' 2 = 0 := by unfold hP'' pP pP'; norm_num

theorem continuous_hP'' : Continuous hP'' := by unfold hP'' pP pP'; fun_prop

/-- `h''`, extended by `0` beyond `2`. -/
noncomputable def hBdd (t : ℝ) : ℝ := if t ≤ 2 then hP'' t else 0

theorem hBd_of_two_le {s : ℝ} (hs : 2 ≤ s) : hBd s = 0 := by
  unfold hBd
  split_ifs with h
  · have : s = 2 := le_antisymm h hs
    subst this; exact hP'_two
  · rfl

/-- `h'` is differentiable on `(0, ∞)` (across `t = 2` since `h''(2) = 0`). -/
theorem hasDerivAt_hBd {t : ℝ} (ht : 0 < t) : HasDerivAt hBd (hBdd t) t := by
  rcases lt_trichotomy t 2 with h | h | h
  · have : hBd =ᶠ[nhds t] hP' := by
      filter_upwards [Iio_mem_nhds h] with s hs
      unfold hBd; rw [if_pos hs.le]
    rw [hBdd, if_pos h.le]
    exact (hasDerivAt_hP' t).congr_of_eventuallyEq this
  · subst h
    rw [hBdd, if_pos le_rfl, hP''_two]
    have hl : HasDerivWithinAt hBd 0 (Iic 2) 2 := by
      have := (hasDerivAt_hP' 2).hasDerivWithinAt (s := Iic 2)
      rw [hP''_two] at this
      refine this.congr_of_eventuallyEq ?_ (by unfold hBd; rw [if_pos le_rfl])
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : s ≤ 2 := hs
      unfold hBd; rw [if_pos hs']
    have hr : HasDerivWithinAt hBd 0 (Ici 2) 2 := by
      refine (hasDerivWithinAt_const (2:ℝ) (Ici 2) (0:ℝ)).congr_of_eventuallyEq ?_
        (hBd_of_two_le le_rfl)
      filter_upwards [self_mem_nhdsWithin] with s hs using hBd_of_two_le hs
    have := hl.union hr
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
  · have : hBd =ᶠ[nhds t] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds h] with s hs using hBd_of_two_le hs.le
    rw [hBdd, if_neg (not_le.2 h)]
    exact (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq this

/-- `g''(u) = e^{2u} h''(eᵘ) + eᵘ h'(eᵘ)`. -/
noncomputable def gL'' (u : ℝ) : ℝ :=
  hBdd (Real.exp u) * Real.exp u * Real.exp u + hBd (Real.exp u) * Real.exp u

theorem hasDerivAt_gL' (u : ℝ) : HasDerivAt gL' (gL'' u) u := by
  have h1 := (hasDerivAt_hBd (Real.exp_pos u)).comp u (Real.hasDerivAt_exp u)
  have : gL' = fun u => hBd (Real.exp u) * Real.exp u := rfl
  rw [this]
  exact (h1.mul (Real.hasDerivAt_exp u)).congr_deriv (by unfold gL''; simp only [Function.comp])

theorem hBdd_eq {t : ℝ} (ht : 0 < t) : hBdd t = (Icc (0 : ℝ) 2).indicator hP'' t := by
  by_cases h2 : t ≤ 2
  · rw [indicator_of_mem (show t ∈ Icc (0:ℝ) 2 from ⟨ht.le, h2⟩), hBdd, if_pos h2]
  · rw [indicator_of_notMem (fun (hm : t ∈ Icc (0 : ℝ) 2) => h2 hm.2), hBdd, if_neg h2]

theorem gL''_G_eq {t : ℝ} (ht : 0 < t) :
    hBdd t * t + hBd t = (Icc (0 : ℝ) 2).indicator (fun t => hP'' t * t + hP' t) t := by
  rw [hBdd_eq ht, hBd_eq ht]
  by_cases h2 : t ∈ Icc (0 : ℝ) 2
  · rw [indicator_of_mem h2, indicator_of_mem h2, indicator_of_mem h2]
  · rw [indicator_of_notMem h2, indicator_of_notMem h2, indicator_of_notMem h2]; ring

theorem gL''_G2_eq {t : ℝ} (ht : 0 < t) :
    t * (hBdd t * t + hBd t) ^ 2 =
      (Icc (0 : ℝ) 2).indicator (fun t => t * (hP'' t * t + hP' t) ^ 2) t := by
  rw [gL''_G_eq ht]
  by_cases h2 : t ∈ Icc (0 : ℝ) 2
  · rw [indicator_of_mem h2, indicator_of_mem h2]
  · rw [indicator_of_notMem h2, indicator_of_notMem h2]; ring

theorem integrable_gL'' : Integrable gL'' := by
  have : gL'' = fun u => Real.exp u • (hBdd (Real.exp u) * Real.exp u + hBd (Real.exp u)) := by
    ext u; rw [smul_eq_mul, gL'']; ring
  rw [this]
  exact (integrable_comp_exp_book (fun t => hBdd t * t + hBd t)).2
    (integrableOn_Ioi_of_eq_indicator (by unfold hP'' pP pP' hP'; fun_prop) fun t ht => gL''_G_eq ht)

theorem integrable_gL''_sq : Integrable fun u => gL'' u ^ 2 := by
  have : (fun u => gL'' u ^ 2) = fun u => Real.exp u •
      (Real.exp u * (hBdd (Real.exp u) * Real.exp u + hBd (Real.exp u)) ^ 2) := by
    ext u; rw [smul_eq_mul, gL'']; ring
  rw [this]
  exact (integrable_comp_exp_book (fun t => t * (hBdd t * t + hBd t) ^ 2)).2
    (integrableOn_Ioi_of_eq_indicator (by unfold hP'' pP pP' hP'; fun_prop)
      fun t ht => gL''_G2_eq ht)

/-! ## `‖g''‖₂² ≤ 368` -/

theorem hasDerivAt_A2 (t : ℝ) :
    HasDerivAt (fun t : ℝ => (256 / 1 : ℝ) * t ^ 4 + (-4352 / 5 : ℝ) * t ^ 5 + (984 / 1 : ℝ) * t ^ 6 + (-1632 / 7 : ℝ) * t ^ 7 + (-279 / 1 : ℝ) * t ^ 8 + (144 / 1 : ℝ) * t ^ 9 + (45 / 2 : ℝ) * t ^ 10 + (-210 / 11 : ℝ) * t ^ 11 + (-3 / 4 : ℝ) * t ^ 12 + (10 / 13 : ℝ) * t ^ 13 + (1 / 14 : ℝ) * t ^ 14)
      (t * (t * (t * (2 - t) ^ 2 * (1 - t) * (4 + t) + (-5*t^4 + 4*t^3 + 36*t^2 - 56*t + 16)) + t * (2 - t) ^ 2 * (1 - t) * (4 + t)) ^ 2) t := by
  exact ((((((((((((hasDerivAt_pow 4 t).const_mul (256 / 1 : ℝ)).add ((hasDerivAt_pow 5 t).const_mul (-4352 / 5 : ℝ))).add ((hasDerivAt_pow 6 t).const_mul (984 / 1 : ℝ))).add ((hasDerivAt_pow 7 t).const_mul (-1632 / 7 : ℝ))).add ((hasDerivAt_pow 8 t).const_mul (-279 / 1 : ℝ))).add ((hasDerivAt_pow 9 t).const_mul (144 / 1 : ℝ))).add ((hasDerivAt_pow 10 t).const_mul (45 / 2 : ℝ))).add ((hasDerivAt_pow 11 t).const_mul (-210 / 11 : ℝ))).add ((hasDerivAt_pow 12 t).const_mul (-3 / 4 : ℝ))).add ((hasDerivAt_pow 13 t).const_mul (10 / 13 : ℝ))).add ((hasDerivAt_pow 14 t).const_mul (1 / 14 : ℝ))).congr_deriv
    (by push_cast; ring)

theorem integral_A2 {a b : ℝ} :
    ∫ t in a..b, t * (t * (t * (2 - t) ^ 2 * (1 - t) * (4 + t) +
        (-5 * t ^ 4 + 4 * t ^ 3 + 36 * t ^ 2 - 56 * t + 16)) + t * (2 - t) ^ 2 * (1 - t) * (4 + t)) ^ 2 =
      ((256 / 1 : ℝ) * b ^ 4 + (-4352 / 5 : ℝ) * b ^ 5 + (984 / 1 : ℝ) * b ^ 6 + (-1632 / 7 : ℝ) * b ^ 7 +
        (-279 / 1 : ℝ) * b ^ 8 + (144 / 1 : ℝ) * b ^ 9 + (45 / 2 : ℝ) * b ^ 10 + (-210 / 11 : ℝ) * b ^ 11 +
        (-3 / 4 : ℝ) * b ^ 12 + (10 / 13 : ℝ) * b ^ 13 + (1 / 14 : ℝ) * b ^ 14) -
      ((256 / 1 : ℝ) * a ^ 4 + (-4352 / 5 : ℝ) * a ^ 5 + (984 / 1 : ℝ) * a ^ 6 + (-1632 / 7 : ℝ) * a ^ 7 +
        (-279 / 1 : ℝ) * a ^ 8 + (144 / 1 : ℝ) * a ^ 9 + (45 / 2 : ℝ) * a ^ 10 + (-210 / 11 : ℝ) * a ^ 11 +
        (-3 / 4 : ℝ) * a ^ 12 + (10 / 13 : ℝ) * a ^ 13 + (1 / 14 : ℝ) * a ^ 14) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_A2 t)
    ((by fun_prop : Continuous fun t : ℝ => t * (t * (t * (2 - t) ^ 2 * (1 - t) * (4 + t) +
        (-5 * t ^ 4 + 4 * t ^ 3 + 36 * t ^ 2 - 56 * t + 16)) + t * (2 - t) ^ 2 * (1 - t) * (4 + t)) ^ 2
      ).intervalIntegrable _ _)

theorem G2_eq_exp_mul (t : ℝ) :
    t * (hP'' t * t + hP' t) ^ 2 = Real.exp (2 * t - 1) * (t * (t * (t * (2 - t) ^ 2 * (1 - t) * (4 + t) +
        (-5 * t ^ 4 + 4 * t ^ 3 + 36 * t ^ 2 - 56 * t + 16)) + t * (2 - t) ^ 2 * (1 - t) * (4 + t)) ^ 2) := by
  unfold hP'' hP' pP pP'
  rw [show 2 * t - 1 = (t - 1 / 2) + (t - 1 / 2) by ring, Real.exp_add]; ring

theorem integral_G2_le_piece {a b c : ℝ} (hab : a ≤ b) (h0 : 0 ≤ a)
    (hc : ∀ t ∈ Icc a b, Real.exp (2 * t - 1) ≤ c) :
    ∫ t in a..b, t * (hP'' t * t + hP' t) ^ 2 ≤ c * ∫ t in a..b, t * (t * (t * (2 - t) ^ 2 * (1 - t) *
      (4 + t) + (-5 * t ^ 4 + 4 * t ^ 3 + 36 * t ^ 2 - 56 * t + 16)) + t * (2 - t) ^ 2 * (1 - t) * (4 + t)) ^ 2 := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hab
    ((by unfold hP'' hP' pP pP'; fun_prop : Continuous fun t => t * (hP'' t * t + hP' t) ^ 2).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun t : ℝ => c * (t * (t * (t * (2 - t) ^ 2 * (1 - t) * (4 + t) +
        (-5 * t ^ 4 + 4 * t ^ 3 + 36 * t ^ 2 - 56 * t + 16)) + t * (2 - t) ^ 2 * (1 - t) * (4 + t)) ^ 2)
      ).intervalIntegrable _ _) fun t ht => ?_
  rw [G2_eq_exp_mul]
  have hp : 0 ≤ t * (t * (t * (2 - t) ^ 2 * (1 - t) * (4 + t) + (-5 * t ^ 4 + 4 * t ^ 3 + 36 * t ^ 2 -
      56 * t + 16)) + t * (2 - t) ^ 2 * (1 - t) * (4 + t)) ^ 2 := by
    have : 0 ≤ t := le_trans h0 ht.1
    positivity
  exact mul_le_mul_of_nonneg_right (hc t ht) hp

theorem integral_G2_le : ∫ t in (0:ℝ)..2, t * (hP'' t * t + hP' t) ^ 2 ≤ 368 := by
  have hc : Continuous fun t => t * (hP'' t * t + hP' t) ^ 2 := by unfold hP'' hP' pP pP'; fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  have he1 : Real.exp 1 ≤ 2.7182818286 := Real.exp_one_lt_d9.le
  have he3 : Real.exp 3 ≤ 20.1 := by
    have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]; calc Real.exp 1 ^ 3 ≤ 2.7182818286 ^ 3 := by gcongr
      _ ≤ 20.1 := by norm_num
  have h1 := integral_G2_le_piece (a := 0) (b := 1) (c := Real.exp 1) (by norm_num) le_rfl
    fun t ht => Real.exp_le_exp.2 (by linarith [ht.2])
  have h2 := integral_G2_le_piece (a := 1) (b := 2) (c := Real.exp 3) (by norm_num)
    (by norm_num) fun t ht => Real.exp_le_exp.2 (by linarith [ht.2])
  rw [integral_A2] at h1 h2
  norm_num at h1 h2
  have he0 := Real.exp_pos 1
  nlinarith

/-- **`‖g''‖₂² ≤ 368`**. -/
theorem integral_gL''_sq_le : ∫ u, gL'' u ^ 2 ≤ 368 := by
  have e1 : (fun u => gL'' u ^ 2) = fun u => Real.exp u •
      (Real.exp u * (hBdd (Real.exp u) * Real.exp u + hBd (Real.exp u)) ^ 2) := by
    ext u; rw [smul_eq_mul, gL'']; ring
  rw [e1, integral_comp_exp_book (fun t => t * (hBdd t * t + hBd t) ^ 2)]
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => gL''_G2_eq ht)]
  rw [setIntegral_indicator measurableSet_Icc]
  have : Set.Ioi (0 : ℝ) ∩ Icc 0 2 = Set.Ioc 0 2 := by
    ext t; simp only [mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]; constructor
    · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, h1.le, h2⟩
  rw [this, ← intervalIntegral.integral_of_le (by norm_num)]
  exact integral_G2_le

/-! ## `∫_{|ξ| > H/2π} |ĝ|² ≤ ‖g''‖₂²/H⁴` -/

theorem differentiable_gC' : Differentiable ℝ fun u => (gL' u : ℂ) :=
  fun u => ((hasDerivAt_gL' u).ofReal_comp).differentiableAt

theorem deriv_gC' : deriv (fun u => (gL' u : ℂ)) = fun u => (gL'' u : ℂ) := by
  ext u; exact ((hasDerivAt_gL' u).ofReal_comp).deriv

theorem tail_fourier_gC_le' {H : ℝ} (hH0 : 0 < H) :
    ∫ ξ in (Icc (-(H / (2 * π))) (H / (2 * π)))ᶜ, ‖𝓕 gC ξ‖ ^ 2 ≤ 368 / H ^ 4 := by
  set S := Icc (-(H / (2 * π))) (H / (2 * π)) with hS
  have hπ := Real.pi_pos
  set g'C : ℝ → ℂ := fun u => (gL' u : ℂ) with hg'C
  set g''C : ℝ → ℂ := fun u => (gL'' u : ℂ) with hg''C
  have hint' : Integrable g'C := integrable_gL'.ofReal
  have hint'' : Integrable g''C := integrable_gL''.ofReal
  have hL2'' : MemLp g''C 2 := by
    refine (memLp_two_iff_integrable_sq_norm hint''.aestronglyMeasurable).2 ?_
    have : (fun u => ‖g''C u‖ ^ 2) = fun u => gL'' u ^ 2 := by
      ext u; rw [hg''C, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [this]; exact integrable_gL''_sq
  have hfd1 := Real.fourier_deriv integrable_gC differentiable_gC (by rw [deriv_gC]; exact hint')
  rw [deriv_gC] at hfd1
  have hfd2 := Real.fourier_deriv hint' differentiable_gC' (by rw [deriv_gC']; exact hint'')
  rw [deriv_gC'] at hfd2
  have hF'' := TernaryGoldbach.memLp_fourier hint'' hL2''
  have hint2 : Integrable fun ξ => ‖𝓕 g''C ξ‖ ^ 2 := (memLp_two_iff_integrable_sq_norm hF''.aestronglyMeasurable).1 hF''
  have hpl := TernaryGoldbach.integral_norm_sq_fourier hint'' hL2''
  have hle : ∀ ξ ∈ Sᶜ, ‖𝓕 gC ξ‖ ^ 2 ≤ ‖𝓕 g''C ξ‖ ^ 2 / H ^ 4 := by
    intro ξ hξ
    have h1 : H ≤ 2 * π * |ξ| := by
      simp only [hS, mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hξ
      have : H / (2 * π) ≤ |ξ| := by
        rcases hξ with h | h
        · have h0 : 0 ≤ H / (2 * π) := by positivity
          have hneg : ξ < 0 := by linarith
          rw [abs_of_neg hneg]; linarith
        · exact h.le.trans (le_abs_self ξ)
      rw [div_le_iff₀ (by positivity)] at this; linarith
    have e1 : 𝓕 g'C ξ = (2 * π * I * ξ) • 𝓕 gC ξ := congrFun hfd1 ξ
    have e2 : 𝓕 g''C ξ = (2 * π * I * ξ) • 𝓕 g'C ξ := congrFun hfd2 ξ
    have hn : ‖(2 * π * I * ξ : ℂ)‖ = 2 * π * |ξ| := by
      rw [show (2 * π * I * ξ : ℂ) = ((2 * π * ξ : ℝ) : ℂ) * I by push_cast; ring, norm_mul,
        Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos hπ]
      norm_num
    have e3 : ‖𝓕 g''C ξ‖ = (2 * π * |ξ|) * ((2 * π * |ξ|) * ‖𝓕 gC ξ‖) := by
      rw [e2, e1, smul_eq_mul, smul_eq_mul, norm_mul (2 * π * I * ξ : ℂ),
        norm_mul (2 * π * I * ξ : ℂ), hn]
    rw [e3, le_div_iff₀ (by positivity)]
    have h4 : H ^ 4 ≤ (2 * π * |ξ|) ^ 4 := pow_le_pow_left₀ hH0.le h1 4
    have hn0 := norm_nonneg (𝓕 gC ξ)
    nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg ‖𝓕 gC ξ‖)]
  have hmeas : MeasurableSet Sᶜ := measurableSet_Icc.compl
  calc ∫ ξ in Sᶜ, ‖𝓕 gC ξ‖ ^ 2 ≤ ∫ ξ in Sᶜ, ‖𝓕 g''C ξ‖ ^ 2 / H ^ 4 :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => by positivity)
          (hint2.div_const _).integrableOn ((ae_restrict_iff' hmeas).2 (Filter.Eventually.of_forall hle))
    _ ≤ ∫ ξ, ‖𝓕 g''C ξ‖ ^ 2 / H ^ 4 :=
        setIntegral_le_integral (hint2.div_const _) (Filter.Eventually.of_forall fun _ => by positivity)
    _ = (∫ u, ‖g''C u‖ ^ 2) / H ^ 4 := by rw [MeasureTheory.integral_div, hpl]
    _ ≤ 368 / H ^ 4 := by
        gcongr
        have : (fun u => ‖g''C u‖ ^ 2) = fun u => gL'' u ^ 2 := by
          ext u; rw [hg''C, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        rw [this]; exact integral_gL''_sq_le

/-- **`‖η₊ − η◦‖₂² ≤ 368/(2·200⁴)`** (`≤ 1.15·10⁻⁷`). -/
theorem integral_sq_etaPlus_sub_etaO_le' :
    ∫ t, (etaPlus t - etaO t) ^ 2 ≤ 368 / 2 / 200 ^ 4 := by
  have hz : ∀ t ∉ Set.Ioi (0:ℝ), (etaPlus t - etaO t) ^ 2 = 0 := fun t ht => by
    rw [etaPlus_of_nonpos (not_lt.1 ht), etaO_of_nonpos (not_lt.1 ht)]; ring
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    ← integral_comp_exp_book (fun t => (etaPlus t - etaO t) ^ 2)]
  have hpt : ∀ u, Real.exp u • (etaPlus (Real.exp u) - etaO (Real.exp u)) ^ 2 =
      ‖gC u - 𝓕 (Kc 200) (-u)‖ ^ 2 * (Real.exp u ^ 3 * Real.exp (-(Real.exp u) ^ 2)) := by
    intro u
    have he := Real.exp_pos u
    have hK := hH_eq_fourier_K (H := 200) (by norm_num) he
    rw [Real.log_exp] at hK
    rw [← hK, gC, gL, smul_eq_mul, etaPlus, etaO_eq he, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, sq_abs,
      show -(Real.exp u) ^ 2 = (-(Real.exp u) ^ 2 / 2) + (-(Real.exp u) ^ 2 / 2) by ring, Real.exp_add]
    ring
  simp_rw [hpt]
  have hL2 := memLp_gC.sub (memLp_gH 200)
  have hint : Integrable fun u => ‖gC u - 𝓕 (Kc 200) (-u)‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm hL2.aestronglyMeasurable).1 hL2
  calc ∫ u, ‖gC u - 𝓕 (Kc 200) (-u)‖ ^ 2 * (Real.exp u ^ 3 * Real.exp (-(Real.exp u) ^ 2))
      ≤ ∫ u, ‖gC u - 𝓕 (Kc 200) (-u)‖ ^ 2 * (1 / 2) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun u => by positivity)
          (hint.mul_const _) (Filter.Eventually.of_forall fun u =>
            mul_le_mul_of_nonneg_left (cube_mul_exp_neg_sq_le (Real.exp_pos u).le) (sq_nonneg _))
    _ = (∫ u, ‖gC u - 𝓕 (Kc 200) (-u)‖ ^ 2) * (1 / 2) := MeasureTheory.integral_mul_const _ _
    _ ≤ 368 / 2 / 200 ^ 4 := by
        rw [integral_norm_sq_gC_sub]
        have := tail_fourier_gC_le' (H := 200) (by norm_num)
        linarith

end TernaryGoldbach.MajorArcs


/- ===== TernaryGoldbach/MajorArcs/EtaONum.lean ===== -/

/-!
# Exact polynomial integrals, and `∫₀² η◦²`, `∫₀² η◦² log t`

`pH cs t = ∑ c_j t^j` (Horner form, rational coefficients) has `∫_a^b t^k pH cs t = pI a b cs k` and
`∫₀² t^k log t · pH cs t = pI 0 2 cs k · log 2 − pJ cs k` exactly (`∫₀² t^m log t =
2^{m+1}/(m+1) · (log 2 − 1/(m+1))`). With `e^x = ∑_{i<14} x^i/i! + O*(15/(14!·14))` for `|x| ≤ 1`
(`Real.exp_bound`, `x = −(t−1)²`), `η◦² = (t(2−t))⁶ e^{−(t−1)²}` is a polynomial up to `1.3·10⁻¹¹`.
-/

open Real MeasureTheory Set Finset
open scoped Nat

namespace TernaryGoldbach.MajorArcs.PolyNum

/-- `∑ c_j t^j` in Horner form. -/
noncomputable def pH : List ℚ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, t => (c : ℝ) + t * pH cs t

theorem continuous_pH : ∀ cs : List ℚ, Continuous (pH cs)
  | [] => by
    have : pH [] = fun _ => 0 := funext fun _ => rfl
    rw [this]; exact continuous_const
  | c :: cs => by
    have : pH (c :: cs) = fun t => (c : ℝ) + t * pH cs t := funext fun _ => rfl
    rw [this]; exact continuous_const.add (continuous_id.mul (continuous_pH cs))

/-- `∑ c_j (b^{k+j+1} − a^{k+j+1})/(k+j+1)`. -/
def pI (a b : ℚ) : List ℚ → ℕ → ℚ
  | [], _ => 0
  | c :: cs, k => c * (b ^ (k + 1) - a ^ (k + 1)) / (k + 1) + pI a b cs (k + 1)

/-- `∑ c_j 2^{k+j+1}/(k+j+1)²`. -/
def pJ : List ℚ → ℕ → ℚ
  | [], _ => 0
  | c :: cs, k => c * 2 ^ (k + 1) / ((k + 1) * (k + 1)) + pJ cs (k + 1)

theorem integral_pow_mul_pH (a b : ℚ) : ∀ (cs : List ℚ) (k : ℕ),
    ∫ t in (a : ℝ)..b, t ^ k * pH cs t = (pI a b cs k : ℝ)
  | [], k => by simp [pH, pI]
  | c :: cs, k => by
    have e : (fun t : ℝ => t ^ k * pH (c :: cs) t) =
        fun t => (c : ℝ) * t ^ k + t ^ (k + 1) * pH cs t := by
      funext t; simp only [pH]; ring
    rw [e, intervalIntegral.integral_add, intervalIntegral.integral_const_mul, integral_pow,
      integral_pow_mul_pH a b cs (k + 1)]
    · simp only [pI]; push_cast; ring
    · exact (continuous_const.mul (continuous_pow k)).intervalIntegrable _ _
    · exact ((continuous_pow (k + 1)).mul (continuous_pH cs)).intervalIntegrable _ _

theorem continuous_pow_mul_log (k : ℕ) : Continuous fun t : ℝ => t ^ (k + 1) * Real.log t := by
  have e : (fun t : ℝ => t ^ (k + 1) * Real.log t) = fun t => t ^ k * (t * Real.log t) := by
    funext t; ring
  rw [e]; exact (continuous_pow k).mul Real.continuous_mul_log

/-- `∫₀² t^{k+1} log t = 2^{k+2}/(k+2) · (log 2 − 1/(k+2))`. -/
theorem integral_pow_mul_log (k : ℕ) :
    ∫ t in (0 : ℝ)..2, t ^ (k + 1) * Real.log t =
      2 ^ (k + 2) / ((k : ℝ) + 2) * (Real.log 2 - 1 / ((k : ℝ) + 2)) := by
  have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  set F : ℝ → ℝ := fun t => t ^ (k + 2) / ((k : ℝ) + 2) * (Real.log t - 1 / ((k : ℝ) + 2)) with hF
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 2, HasDerivAt F (x ^ (k + 1) * Real.log x) x := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have h1 := (hasDerivAt_pow (k + 2) x).div_const ((k : ℝ) + 2)
    have h2 := (Real.hasDerivAt_log hx0.ne').sub_const (1 / ((k : ℝ) + 2))
    have h := h1.mul h2
    exact h.congr_deriv (by field_simp [hk.ne']; push_cast; ring)
  have hcont : ContinuousOn F (Icc 0 2) := by
    have e : F = fun t => t ^ (k + 1) * (t * Real.log t) / ((k : ℝ) + 2) -
        t ^ (k + 2) / ((k : ℝ) + 2) / ((k : ℝ) + 2) := by
      funext t; simp only [hF]; ring
    rw [e]
    exact (((continuous_pow (k + 1)).mul Real.continuous_mul_log).div_const _ |>.sub
      (((continuous_pow (k + 2)).div_const _).div_const _)).continuousOn
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hcont hderiv
    ((continuous_pow_mul_log k).intervalIntegrable _ _)]
  simp only [hF]
  rw [zero_pow (by omega), zero_div, zero_mul, sub_zero]

/-- `∫₀² t^{k+1} log t · pH cs t = pI 0 2 cs (k+1) · log 2 − pJ cs (k+1)`. -/
theorem integral_pow_log_mul_pH : ∀ (cs : List ℚ) (k : ℕ),
    ∫ t in (0 : ℝ)..2, t ^ (k + 1) * Real.log t * pH cs t =
      (pI 0 2 cs (k + 1) : ℝ) * Real.log 2 - pJ cs (k + 1)
  | [], k => by simp [pH, pI, pJ]
  | c :: cs, k => by
    have e : (fun t : ℝ => t ^ (k + 1) * Real.log t * pH (c :: cs) t) =
        fun t => (c : ℝ) * (t ^ (k + 1) * Real.log t) + t ^ (k + 1 + 1) * Real.log t * pH cs t := by
      funext t; simp only [pH]; ring
    rw [e, intervalIntegral.integral_add, intervalIntegral.integral_const_mul, integral_pow_mul_log,
      integral_pow_log_mul_pH cs (k + 1)]
    · simp only [pI, pJ]; push_cast; field_simp; ring
    · exact (continuous_const.mul (continuous_pow_mul_log k)).intervalIntegrable _ _
    · exact ((continuous_pow_mul_log (k + 1)).mul (continuous_pH cs)).intervalIntegrable _ _

/-! ### `η◦²` as a polynomial -/

/-- `e^{−(t−1)²}` to 14 terms, times `(t(2−t))⁶`, is `t⁶ pH csA`. -/
def csA : List ℚ := [(63633137 / 2702700 : ℚ), (-229079293 / 9729720 : ℚ), (-715872799 / 24324300 : ℚ), (290894369 / 9266400 : ℚ), (15529499 / 772200 : ℚ), (-488236967 / 23587200 : ℚ), (-12010379 / 1201200 : ℚ), (425799491 / 47900160 : ℚ), (1884273863 / 479001600 : ℚ), (-1712803 / 623700 : ℚ), (-154550161 / 119750400 : ℚ), (85506371 / 119750400 : ℚ), (18057623 / 79833600 : ℚ), (26223343 / 778377600 : ℚ), (-428179783 / 1556755200 : ℚ), (88249621 / 345945600 : ℚ), (-131700773 / 566092800 : ℚ), (193958 / 868725 : ℚ), (-48011939 / 259459200 : ℚ), (102602341 / 778377600 : ℚ), (-9981481 / 119750400 : ℚ), (932201 / 19958400 : ℚ), (-195557 / 8553600 : ℚ), (2322049 / 239500800 : ℚ), (-188471 / 53222400 : ℚ), (103 / 93555 : ℚ), (-63511 / 222393600 : ℚ), (2839 / 47174400 : ℚ), (-10349 / 1037836800 : ℚ), (323 / 259459200 : ℚ), (-19 / 172972800 : ℚ), (19 / 3113510400 : ℚ), (-1 / 6227020800 : ℚ)]

theorem P0_sq (t : ℝ) : P0 t ^ 2 = (t * (2 - t)) ^ 6 * Real.exp (-(t - 1) ^ 2) := by
  unfold P0
  have : Real.exp (-(t - 1) ^ 2) = Real.exp (-(t - 1) ^ 2 / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [this]; ring

theorem pH_csA (t : ℝ) :
    (t * (2 - t)) ^ 6 * ∑ i ∈ range 14, (-(t - 1) ^ 2) ^ i / (i ! : ℝ) = t ^ 6 * pH csA t := by
  simp only [csA, pH, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  push_cast
  ring

/-- The Taylor error: `|η◦(t)² − t⁶ pH csA t| ≤ (t(2−t))⁶ ε` with `ε = 15/(14!·14)`. -/
theorem P0_sq_approx {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 2) :
    |P0 t ^ 2 - t ^ 6 * pH csA t| ≤ (t * (2 - t)) ^ 6 * (15 / (14 ! * 14)) := by
  have hx : |(-(t - 1) ^ 2)| ≤ 1 := by
    rw [abs_neg, abs_of_nonneg (sq_nonneg _)]; nlinarith
  have hb := Real.exp_bound hx (n := 14) (by norm_num)
  rw [P0_sq, ← pH_csA, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left (hb.trans ?_) (by positivity)
  have h1 : |(-(t - 1) ^ 2)| ^ 14 ≤ 1 := pow_le_one₀ (abs_nonneg _) hx
  have h2 : (0 : ℝ) ≤ (Nat.succ 14 : ℝ) / (14 ! * 14) := by positivity
  calc |(-(t - 1) ^ 2)| ^ 14 * ((Nat.succ 14 : ℝ) / (14 ! * 14)) ≤ 1 * ((Nat.succ 14 : ℝ) / (14 ! * 14)) :=
        mul_le_mul_of_nonneg_right h1 h2
    _ = 15 / (14 ! * 14) := by push_cast; ring

theorem tt_le {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 2) : 0 ≤ t * (2 - t) ∧ t * (2 - t) ≤ 1 :=
  ⟨mul_nonneg ht0 (by linarith), by nlinarith [sq_nonneg (t - 1)]⟩

theorem csA_val : (6402059973 : ℚ) / 10 ^ 10 + 2 * (15 / (14 ! * 14)) ≤ pI 0 2 csA 6 ∧
    pI 0 2 csA 6 + 2 * (15 / (14 ! * 14)) ≤ 6402059974 / 10 ^ 10 := by
  decide +kernel

/-- **`0.640205997 ≤ ∫₀² η◦² ≤ 0.640205998`** (value `0.6402059973663…`). -/
theorem integral_P0_sq : 0.640205997 ≤ ∫ t in (0 : ℝ)..2, P0 t ^ 2 * 1 ∧
    ∫ t in (0 : ℝ)..2, P0 t ^ 2 * 1 ≤ 0.640205998 := by
  have hI := integral_pow_mul_pH 0 2 csA 6
  push_cast at hI
  have hc : Continuous fun t : ℝ => P0 t ^ 2 * 1 := by unfold P0; fun_prop
  have hd : |(∫ t in (0 : ℝ)..2, P0 t ^ 2 * 1) - ∫ t in (0 : ℝ)..2, t ^ 6 * pH csA t| ≤
      (15 / (14 ! * 14)) * |(2 : ℝ) - 0| := by
    have hp : IntervalIntegrable (fun t : ℝ => t ^ 6 * pH csA t) volume 0 2 :=
      ((continuous_pow 6).mul (continuous_pH csA)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub (hc.intervalIntegrable _ _) hp]
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    rw [uIoc_of_le (by norm_num)] at ht
    rw [Real.norm_eq_abs, mul_one]
    have h := P0_sq_approx ht.1.le ht.2
    have h6 : (t * (2 - t)) ^ 6 ≤ 1 := pow_le_one₀ (tt_le ht.1.le ht.2).1 (tt_le ht.1.le ht.2).2
    calc _ ≤ (t * (2 - t)) ^ 6 * (15 / (14 ! * 14)) := h
      _ ≤ 1 * (15 / (14 ! * 14)) := mul_le_mul_of_nonneg_right h6 (by positivity)
      _ = _ := one_mul _
  rw [hI] at hd
  have hq := csA_val
  have q1 := (Rat.cast_le (K := ℝ)).2 hq.1
  have q2 := (Rat.cast_le (K := ℝ)).2 hq.2
  push_cast at q1 q2 hd
  rw [abs_le] at hd
  constructor <;> nlinarith [hd.1, hd.2]

/-- `(t(2−t))⁶ |log t| ≤ 3` on `(0, 2]`. -/
theorem tt_log_le {t : ℝ} (ht0 : 0 < t) (ht2 : t ≤ 2) : (t * (2 - t)) ^ 6 * |Real.log t| ≤ 3 := by
  obtain ⟨h0, h1⟩ := tt_le ht0.le ht2
  have hl1 : |Real.log t| ≤ 1 / t + 1 := by
    rcases le_total t 1 with h | h
    · rw [abs_of_nonpos (Real.log_nonpos ht0.le h)]
      have := Real.one_sub_inv_le_log_of_pos ht0
      rw [one_div]; have : 0 < t⁻¹ := inv_pos.2 ht0; linarith
    · rw [abs_of_nonneg (Real.log_nonneg h)]
      have := Real.log_le_sub_one_of_pos ht0
      have : 0 < 1 / t := by positivity
      linarith
  have h5 : (t * (2 - t)) ^ 6 * (1 / t) = (t * (2 - t)) ^ 5 * (2 - t) := by field_simp
  have h6 : (t * (2 - t)) ^ 5 ≤ 1 := pow_le_one₀ h0 h1
  have h6' : (t * (2 - t)) ^ 6 ≤ 1 := pow_le_one₀ h0 h1
  have h50 : 0 ≤ (t * (2 - t)) ^ 5 := pow_nonneg h0 5
  calc (t * (2 - t)) ^ 6 * |Real.log t| ≤ (t * (2 - t)) ^ 6 * (1 / t + 1) :=
        mul_le_mul_of_nonneg_left hl1 (pow_nonneg h0 6)
    _ = (t * (2 - t)) ^ 5 * (2 - t) + (t * (2 - t)) ^ 6 := by rw [mul_add, h5, mul_one]
    _ ≤ 1 * 2 + 1 := by nlinarith
    _ = 3 := by norm_num

theorem csA_log_val :
    (-2109479 : ℚ) / 10 ^ 8 + 6 * (15 / (14 ! * 14)) ≤
        pI 0 2 csA 6 * (6931471803 / 10 ^ 10) - pJ csA 6 ∧
      pI 0 2 csA 6 * (6931471808 / 10 ^ 10) - pJ csA 6 + 6 * (15 / (14 ! * 14)) ≤
        -2109477 / 10 ^ 8 ∧ 0 ≤ pI 0 2 csA 6 := by
  decide +kernel

/-- **`−0.02109479 ≤ ∫₀² η◦² log t ≤ −0.02109477`** (value `−0.0210947786988…`). -/
theorem integral_P0_sq_log : -0.02109479 ≤ ∫ t in (0 : ℝ)..2, P0 t ^ 2 * Real.log t ∧
    ∫ t in (0 : ℝ)..2, P0 t ^ 2 * Real.log t ≤ -0.02109477 := by
  have hI := integral_pow_log_mul_pH csA 5
  push_cast at hI
  have hc : IntervalIntegrable (fun t : ℝ => P0 t ^ 2 * Real.log t) volume 0 2 := by
    have e : (fun t : ℝ => P0 t ^ 2 * Real.log t) =
        fun t => (t ^ 5 * (2 - t) ^ 6 * Real.exp (-(t - 1) ^ 2)) * (t * Real.log t) := by
      funext t; rw [P0_sq]; ring
    rw [e]
    exact ((by fun_prop : Continuous fun t : ℝ => t ^ 5 * (2 - t) ^ 6 * Real.exp (-(t - 1) ^ 2)).mul
      Real.continuous_mul_log).intervalIntegrable _ _
  have hd : |(∫ t in (0 : ℝ)..2, P0 t ^ 2 * Real.log t) -
      ∫ t in (0 : ℝ)..2, t ^ (5 + 1) * Real.log t * pH csA t| ≤ (3 * (15 / (14 ! * 14))) * |(2 : ℝ) - 0| := by
    have hp : IntervalIntegrable (fun t : ℝ => t ^ (5 + 1) * Real.log t * pH csA t) volume 0 2 :=
      ((continuous_pow_mul_log 5).mul (continuous_pH csA)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub hc hp]
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    rw [uIoc_of_le (by norm_num)] at ht
    rw [Real.norm_eq_abs]
    have h := P0_sq_approx ht.1.le ht.2
    have e : P0 t ^ 2 * Real.log t - t ^ (5 + 1) * Real.log t * pH csA t =
        (P0 t ^ 2 - t ^ 6 * pH csA t) * Real.log t := by ring
    rw [e, abs_mul]
    have hl := tt_log_le ht.1 ht.2
    calc |P0 t ^ 2 - t ^ 6 * pH csA t| * |Real.log t| ≤
          (t * (2 - t)) ^ 6 * (15 / (14 ! * 14)) * |Real.log t| :=
          mul_le_mul_of_nonneg_right h (abs_nonneg _)
      _ = (t * (2 - t)) ^ 6 * |Real.log t| * (15 / (14 ! * 14)) := by ring
      _ ≤ 3 * (15 / (14 ! * 14)) := mul_le_mul_of_nonneg_right hl (by positivity)
  rw [hI] at hd
  have hq := csA_log_val
  have q1 := (Rat.cast_le (K := ℝ)).2 hq.1
  have q2 := (Rat.cast_le (K := ℝ)).2 hq.2.1
  have q3 := (Rat.cast_le (K := ℝ)).2 hq.2.2
  push_cast at q1 q2 q3 hd
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have m1 := mul_le_mul_of_nonneg_left l1.le q3
  have m2 := mul_le_mul_of_nonneg_left l2.le q3
  rw [abs_le] at hd
  constructor <;> nlinarith [hd.1, hd.2]

end TernaryGoldbach.MajorArcs.PolyNum


/- ===== TernaryGoldbach/MajorArcs/EtaPlusSqLog.lean ===== -/

/-!
# [H, (9.94)]: `∫ η₊² log(xt) dt`, from `η◦` and Parseval

With `A = ∫₀^∞ η₊²` and `B = ∫₀^∞ η₊² log t`, `∫ η₊² log(xt) = A log x + B`. Write
`η₊² = η◦² + 2(η₊ − η◦)η◦ + (η₊ − η◦)²`.
* The `η◦` integrals are elementary (`η◦ = (t(2 − t))³ e^{−(t−1)²/2}` on `[0, 2]`); they are a
  computation (`integral_P0_sq`, `integral_P0_sq_log` in `EtaONum.lean`).
* `(η₊ − η◦)²`: `‖η₊ − η◦‖₂² ≤ 368/(2·200⁴)` (`HHFourier2.lean`), and with the weight `|log t|` the
  same bound times `0.37`.
* The cross terms: in `u = log t`, `(η₊ − η◦)η◦ dt = (g_H − g)(u) W(u) du` with
  `W = g · e^{3u − e^{2u}}` (and `u W` for the `log t` weight). Since `g − g_H` has its Fourier
  transform supported on `|ξ| > H/2π`, Parseval gives `|∫ (g_H − g) W| ≤ ∫_{|ξ| > H/2π} |ĝ| |Ŵ|`, and
  both tails are `O(H⁻⁴)` (`‖g''‖₂`, `‖W''‖₂`). This replaces [H]'s Cauchy–Schwarz on all of `L²`,
  which loses a factor `10⁶` here.
-/

open Real MeasureTheory FourierTransform Set
open Complex (I)

namespace TernaryGoldbach.MajorArcs

open TernaryGoldbach.Helfgott (hBase hH etaPlus hP hP' hasDerivAt_hP continuous_hP' hBase_eq_hP)

/-! ### The weights `W₀ = g E` and `W₁ = u g E` -/

/-- `E(u) = e^{3u} e^{−e^{2u}}`. -/
noncomputable def Ew (u : ℝ) : ℝ := Real.exp u ^ 3 * Real.exp (-(Real.exp u) ^ 2)
noncomputable def Ew' (u : ℝ) : ℝ := (3 - 2 * Real.exp u ^ 2) * Ew u
noncomputable def Ew'' (u : ℝ) : ℝ := ((3 - 2 * Real.exp u ^ 2) ^ 2 - 4 * Real.exp u ^ 2) * Ew u

theorem hasDerivAt_Ew (u : ℝ) : HasDerivAt Ew (Ew' u) u := by
  have he := Real.hasDerivAt_exp u
  have h1 := he.pow 3
  have h2 := ((he.pow 2).neg).exp
  have := h1.mul h2
  have hf : Ew = (Real.exp ^ 3 * fun x : ℝ => Real.exp ((-Real.exp ^ 2) x)) := by
    funext v; simp [Ew]
  have hE := this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => congrFun hf v)
  exact hE.congr_deriv (by unfold Ew' Ew; simp only [Pi.pow_apply, Pi.neg_apply]; push_cast; ring)

theorem hasDerivAt_Ew' (u : ℝ) : HasDerivAt Ew' (Ew'' u) u := by
  have he := Real.hasDerivAt_exp u
  have h1 : HasDerivAt (fun u => 3 - 2 * Real.exp u ^ 2) (-(2 * (2 * Real.exp u * Real.exp u))) u := by
    have := ((he.pow 2).const_mul 2).const_sub 3
    exact this.congr_deriv (by push_cast; ring)
  have := h1.mul (hasDerivAt_Ew u)
  unfold Ew''
  have e : Ew' = fun u => (3 - 2 * Real.exp u ^ 2) * Ew u := rfl
  rw [e]
  exact this.congr_deriv (by unfold Ew' Ew; push_cast; ring)

noncomputable def W0 (u : ℝ) : ℝ := gL u * Ew u
noncomputable def W0' (u : ℝ) : ℝ := gL' u * Ew u + gL u * Ew' u
noncomputable def W0'' (u : ℝ) : ℝ := gL'' u * Ew u + 2 * (gL' u * Ew' u) + gL u * Ew'' u

theorem hasDerivAt_W0 (u : ℝ) : HasDerivAt W0 (W0' u) u :=
  (hasDerivAt_gL u).mul (hasDerivAt_Ew u)

theorem hasDerivAt_W0' (u : ℝ) : HasDerivAt W0' (W0'' u) u := by
  have h := ((hasDerivAt_gL' u).mul (hasDerivAt_Ew u)).add ((hasDerivAt_gL u).mul (hasDerivAt_Ew' u))
  have hf : (gL' * Ew + gL * Ew') = W0' := by funext v; rfl
  rw [hf] at h
  exact h.congr_deriv (by unfold W0''; ring)

noncomputable def W1 (u : ℝ) : ℝ := u * W0 u
noncomputable def W1' (u : ℝ) : ℝ := W0 u + u * W0' u
noncomputable def W1'' (u : ℝ) : ℝ := 2 * W0' u + u * W0'' u

theorem hasDerivAt_W1 (u : ℝ) : HasDerivAt W1 (W1' u) u := by
  have h := (hasDerivAt_id' u).mul (hasDerivAt_W0 u)
  have hf : ((fun x : ℝ => x) * W0) = W1 := by funext v; rfl
  rw [hf] at h
  exact h.congr_deriv (by unfold W1'; ring)

theorem hasDerivAt_W1' (u : ℝ) : HasDerivAt W1' (W1'' u) u := by
  have h := (hasDerivAt_W0 u).add ((hasDerivAt_id' u).mul (hasDerivAt_W0' u))
  have hf : (W0 + (fun x : ℝ => x) * W0') = W1' := by funext v; rfl
  rw [hf] at h
  exact h.congr_deriv (by unfold W1''; ring)

/-! ### Fourier tails -/

/-- **`∫_{|ξ| > H/2π} |Ŵ|² ≤ ‖W''‖₂²/H⁴`** for `W ∈ C²` with `W, W', W''` integrable and
`W'' ∈ L²` (as `tail_fourier_gC_le'`). -/
theorem tail_fourier_le_deriv2 {W W' W'' : ℝ → ℝ} (hW : ∀ u, HasDerivAt W (W' u) u)
    (hW' : ∀ u, HasDerivAt W' (W'' u) u) (i0 : Integrable W) (i1 : Integrable W')
    (i2 : Integrable W'') (i22 : Integrable fun u => W'' u ^ 2) {H : ℝ} (hH0 : 0 < H) :
    ∫ ξ in (Icc (-(H / (2 * π))) (H / (2 * π)))ᶜ, ‖𝓕 (fun u => (W u : ℂ)) ξ‖ ^ 2 ≤
      (∫ u, W'' u ^ 2) / H ^ 4 := by
  set S := Icc (-(H / (2 * π))) (H / (2 * π)) with hS
  have hπ := Real.pi_pos
  set WC : ℝ → ℂ := fun u => (W u : ℂ) with hWC
  set W'C : ℝ → ℂ := fun u => (W' u : ℂ) with hW'C
  set W''C : ℝ → ℂ := fun u => (W'' u : ℂ) with hW''C
  have hint : Integrable WC := i0.ofReal
  have hint' : Integrable W'C := i1.ofReal
  have hint'' : Integrable W''C := i2.ofReal
  have hdiff : Differentiable ℝ WC := fun u => ((hW u).ofReal_comp).differentiableAt
  have hdiff' : Differentiable ℝ W'C := fun u => ((hW' u).ofReal_comp).differentiableAt
  have hder : deriv WC = W'C := by ext u; exact ((hW u).ofReal_comp).deriv
  have hder' : deriv W'C = W''C := by ext u; exact ((hW' u).ofReal_comp).deriv
  have hL2'' : MemLp W''C 2 := by
    refine (memLp_two_iff_integrable_sq_norm hint''.aestronglyMeasurable).2 ?_
    have : (fun u => ‖W''C u‖ ^ 2) = fun u => W'' u ^ 2 := by
      ext u; rw [hW''C, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [this]; exact i22
  have hfd1 := Real.fourier_deriv hint hdiff (by rw [hder]; exact hint')
  rw [hder] at hfd1
  have hfd2 := Real.fourier_deriv hint' hdiff' (by rw [hder']; exact hint'')
  rw [hder'] at hfd2
  have hF'' := TernaryGoldbach.memLp_fourier hint'' hL2''
  have hint2 : Integrable fun ξ => ‖𝓕 W''C ξ‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm hF''.aestronglyMeasurable).1 hF''
  have hpl := TernaryGoldbach.integral_norm_sq_fourier hint'' hL2''
  have hle : ∀ ξ ∈ Sᶜ, ‖𝓕 WC ξ‖ ^ 2 ≤ ‖𝓕 W''C ξ‖ ^ 2 / H ^ 4 := by
    intro ξ hξ
    have h1 : H ≤ 2 * π * |ξ| := by
      simp only [hS, mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hξ
      have : H / (2 * π) ≤ |ξ| := by
        rcases hξ with h | h
        · have h0 : 0 ≤ H / (2 * π) := by positivity
          have hneg : ξ < 0 := by linarith
          rw [abs_of_neg hneg]; linarith
        · exact h.le.trans (le_abs_self ξ)
      rw [div_le_iff₀ (by positivity)] at this; linarith
    have e1 : 𝓕 W'C ξ = (2 * π * I * ξ) • 𝓕 WC ξ := congrFun hfd1 ξ
    have e2 : 𝓕 W''C ξ = (2 * π * I * ξ) • 𝓕 W'C ξ := congrFun hfd2 ξ
    have hn : ‖(2 * π * I * ξ : ℂ)‖ = 2 * π * |ξ| := by
      rw [show (2 * π * I * ξ : ℂ) = ((2 * π * ξ : ℝ) : ℂ) * I by push_cast; ring, norm_mul,
        Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos hπ]
      norm_num
    have e3 : ‖𝓕 W''C ξ‖ = (2 * π * |ξ|) * ((2 * π * |ξ|) * ‖𝓕 WC ξ‖) := by
      rw [e2, e1, smul_eq_mul, smul_eq_mul, norm_mul (2 * π * I * ξ : ℂ),
        norm_mul (2 * π * I * ξ : ℂ), hn]
    rw [e3, le_div_iff₀ (by positivity)]
    have h4 : H ^ 4 ≤ (2 * π * |ξ|) ^ 4 := pow_le_pow_left₀ hH0.le h1 4
    have hn0 := norm_nonneg (𝓕 WC ξ)
    nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg ‖𝓕 WC ξ‖)]
  have hmeas : MeasurableSet Sᶜ := measurableSet_Icc.compl
  calc ∫ ξ in Sᶜ, ‖𝓕 WC ξ‖ ^ 2 ≤ ∫ ξ in Sᶜ, ‖𝓕 W''C ξ‖ ^ 2 / H ^ 4 :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => by positivity)
          (hint2.div_const _).integrableOn
          ((ae_restrict_iff' hmeas).2 (Filter.Eventually.of_forall hle))
    _ ≤ ∫ ξ, ‖𝓕 W''C ξ‖ ^ 2 / H ^ 4 :=
        setIntegral_le_integral (hint2.div_const _)
          (Filter.Eventually.of_forall fun _ => by positivity)
    _ = (∫ u, ‖W''C u‖ ^ 2) / H ^ 4 := by rw [MeasureTheory.integral_div, hpl]
    _ = (∫ u, W'' u ^ 2) / H ^ 4 := by
        congr 1; congr 1; ext u; rw [hW''C, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-! ### Parseval and the cross term -/

/-- **Parseval** for `L¹ ∩ L²`: `∫ conj(f̂) ĝ = ∫ conj(f) g`. -/
theorem integral_conj_mul_fourier {f g : ℝ → ℂ} (hf1 : Integrable f) (hf2 : MemLp f 2)
    (hg1 : Integrable g) (hg2 : MemLp g 2) :
    ∫ ξ, (starRingEnd ℂ) (𝓕 f ξ) * 𝓕 g ξ = ∫ x, (starRingEnd ℂ) (f x) * g x := by
  set F : Lp ℂ 2 (volume : Measure ℝ) := hf2.toLp f
  set G : Lp ℂ 2 (volume : Measure ℝ) := hg2.toLp g
  have hF := TernaryGoldbach.fourierL2_ae_eq hf1 hf2
  have hG := TernaryGoldbach.fourierL2_ae_eq hg1 hg2
  have hFf : (F : ℝ → ℂ) =ᵐ[volume] f := hf2.coeFn_toLp
  have hGg : (G : ℝ → ℂ) =ᵐ[volume] g := hg2.coeFn_toLp
  have h := Lp.inner_fourier_eq F G
  rw [L2.inner_def, L2.inner_def] at h
  simp_rw [RCLike.inner_apply'] at h
  calc ∫ ξ, (starRingEnd ℂ) (𝓕 f ξ) * 𝓕 g ξ
      = ∫ ξ, (starRingEnd ℂ) (((𝓕 F : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ) *
          ((𝓕 G : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ :=
        MeasureTheory.integral_congr_ae (by filter_upwards [hF, hG] with ξ h1 h2; rw [h1, h2])
    _ = ∫ x, (starRingEnd ℂ) ((F : ℝ → ℂ) x) * (G : ℝ → ℂ) x := h
    _ = ∫ x, (starRingEnd ℂ) (f x) * g x :=
        MeasureTheory.integral_congr_ae (by filter_upwards [hFf, hGg] with x h1 h2; rw [h1, h2])

/-- `∫ g_H(u) w(u) du = ∫ K(ξ) ŵ(−ξ) dξ` (Fubini). -/
theorem integral_gH_mul (H : ℝ) {w : ℝ → ℂ} (hw : Integrable w) (hwc : Continuous w) :
    ∫ u, 𝓕 (Kc H) (-u) * w u = ∫ ξ, Kc H ξ * 𝓕 w (-ξ) := by
  have e1 : ∀ u, 𝓕 (Kc H) (-u) * w u =
      ∫ ξ, Complex.exp (↑(-2 * π * ξ * -u) * I) * Kc H ξ * w u := by
    intro u; rw [Real.fourier_real_eq_integral_exp_smul, ← MeasureTheory.integral_mul_const]; simp_rw [smul_eq_mul]
  simp_rw [e1]
  rw [integral_integral_swap]
  · congr 1; ext ξ
    rw [Real.fourier_real_eq_integral_exp_smul, ← MeasureTheory.integral_const_mul]
    congr 1; ext u; rw [smul_eq_mul]; ring_nf
  · refine Integrable.mono' (hw.norm.mul_prod (integrable_Kc H).norm) ?_
      (Filter.Eventually.of_forall fun p => ?_)
    · have hK : Measurable (Kc H) :=
        continuous_fourier_gC.measurable.indicator measurableSet_Icc
      exact (((by fun_prop : Measurable fun p : ℝ × ℝ => Complex.exp (↑(-2 * π * p.2 * -p.1) * I)).mul
        (hK.comp measurable_snd)).mul (hwc.measurable.comp measurable_fst)).aestronglyMeasurable
    · rcases p with ⟨u, ξ⟩
      simp only [Function.uncurry_apply_pair, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact le_of_eq (by ring)

/-- `conj(Ŵ(ξ)) = Ŵ(−ξ)` for real `W`. -/
theorem conj_fourier_real (W : ℝ → ℝ) (ξ : ℝ) :
    (starRingEnd ℂ) (𝓕 (fun u => (W u : ℂ)) ξ) = 𝓕 (fun u => (W u : ℂ)) (-ξ) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul, ← integral_conj]
  congr 1; ext u
  rw [smul_eq_mul, smul_eq_mul, map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_ofReal, Complex.conj_I]
  congr 2; push_cast; ring

private theorem abs_re_integral_tail_le {A : Set ℝ} {F G : ℝ → ℂ} {lam : ℝ}
    (hmeas : MeasurableSet A)
    (iA : Integrable fun ξ => ‖F ξ‖ ^ 2) (iB : Integrable fun ξ => ‖G ξ‖ ^ 2)
    (hpt : ∀ ξ, ‖A.indicator F ξ * G (-ξ)‖ ≤
      A.indicator (fun ξ => (lam * ‖F ξ‖ ^ 2 + ‖G ξ‖ ^ 2 / lam) / 2) ξ) :
    |(∫ ξ, A.indicator F ξ * G (-ξ)).re| ≤
      (lam * (∫ ξ in A, ‖F ξ‖ ^ 2) + (∫ ξ in A, ‖G ξ‖ ^ 2) / lam) / 2 := by
  have hsum : Integrable (fun ξ => lam * ‖F ξ‖ ^ 2 + ‖G ξ‖ ^ 2 / lam) :=
    (iA.const_mul lam).add (iB.div_const lam)
  have hscaled : Integrable (fun ξ => (lam * ‖F ξ‖ ^ 2 + ‖G ξ‖ ^ 2 / lam) / 2) :=
    hsum.div_const 2
  have hmajor := hscaled.indicator hmeas
  calc |(∫ ξ, A.indicator (F) ξ * G (-ξ)).re|
      ≤ ‖∫ ξ, A.indicator (F) ξ * G (-ξ)‖ := Complex.abs_re_le_norm _
    _ ≤ ∫ ξ, ‖A.indicator (F) ξ * G (-ξ)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ ξ, A.indicator (fun ξ => (lam * ‖F ξ‖ ^ 2 + ‖G ξ‖ ^ 2 / lam) / 2) ξ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          hmajor
          (Filter.Eventually.of_forall hpt)
    _ = (lam * (∫ ξ in A, ‖F ξ‖ ^ 2) + (∫ ξ in A, ‖G ξ‖ ^ 2) / lam) / 2 := by
        rw [MeasureTheory.integral_indicator hmeas, MeasureTheory.integral_div, integral_add (iA.const_mul lam).integrableOn
          (iB.div_const lam).integrableOn, MeasureTheory.integral_const_mul, MeasureTheory.integral_div]

/-- **The cross term**: for real `W ∈ L¹ ∩ L²` (continuous) and `λ > 0`,
`|∫ (g_H − g) W| ≤ (λ T_g + T_W/λ)/2`, where `T` is the `L²` mass of the Fourier transform beyond
`H/2π`. -/
theorem abs_cross_le {W : ℝ → ℝ} (iW : Integrable W) (mW : MemLp W 2) (cW : Continuous W)
    (H : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    |(∫ u, (𝓕 (Kc H) (-u) - gC u) * (W u : ℂ)).re| ≤
      (lam * (∫ ξ in (Icc (-(H / (2 * π))) (H / (2 * π)))ᶜ, ‖𝓕 gC ξ‖ ^ 2) +
        (∫ ξ in (Icc (-(H / (2 * π))) (H / (2 * π)))ᶜ, ‖𝓕 (fun u => (W u : ℂ)) ξ‖ ^ 2) / lam) / 2 := by
  set S := Icc (-(H / (2 * π))) (H / (2 * π)) with hS
  set WC : ℝ → ℂ := fun u => (W u : ℂ) with hWC
  have iWC : Integrable WC := iW.ofReal
  have mWC : MemLp WC 2 := mW.ofReal
  have cWC : Continuous WC := Complex.continuous_ofReal.comp cW
  have hFg := TernaryGoldbach.memLp_fourier integrable_gC memLp_gC
  have hFW := TernaryGoldbach.memLp_fourier iWC mWC
  -- integrability of the pieces
  have iGH : Integrable fun u => 𝓕 (Kc H) (-u) * WC u :=
    (memLp_gH H).integrable_mul mWC
  have iG : Integrable fun u => gC u * WC u := memLp_gC.integrable_mul mWC
  have hFWneg : MemLp (fun ξ => 𝓕 WC (-ξ)) 2 := hFW.comp_measurePreserving (Measure.measurePreserving_neg _)
  have iK : Integrable fun ξ => Kc H ξ * 𝓕 WC (-ξ) := (memLp_Kc H).integrable_mul hFWneg
  have iFg : Integrable fun ξ => 𝓕 gC ξ * 𝓕 WC (-ξ) := hFg.integrable_mul hFWneg
  -- the two halves
  have h1 : ∫ u, 𝓕 (Kc H) (-u) * WC u = ∫ ξ, Kc H ξ * 𝓕 WC (-ξ) := integral_gH_mul H iWC cWC
  have h2 : (∫ u, gC u * WC u).re = (∫ ξ, 𝓕 gC ξ * 𝓕 WC (-ξ)).re := by
    have hp := integral_conj_mul_fourier integrable_gC memLp_gC iWC mWC
    have e1 : ∫ x, (starRingEnd ℂ) (gC x) * WC x = ∫ x, gC x * WC x := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards with x
      simp [gC, Complex.conj_ofReal]
    have e2 : (∫ ξ, (starRingEnd ℂ) (𝓕 gC ξ) * 𝓕 WC ξ).re = (∫ ξ, 𝓕 gC ξ * 𝓕 WC (-ξ)).re := by
      rw [← Complex.conj_re, ← integral_conj]
      apply congrArg Complex.re
      apply MeasureTheory.integral_congr_ae
      filter_upwards with ξ
      rw [map_mul, Complex.conj_conj, conj_fourier_real W ξ]
    rw [← e1, ← hp, e2]
  -- the difference is `−∫_{Sᶜ} ĝ(ξ) Ŵ(−ξ)`
  have hdiff : (∫ u, (𝓕 (Kc H) (-u) - gC u) * WC u).re =
      -(∫ ξ, Sᶜ.indicator (𝓕 gC) ξ * 𝓕 WC (-ξ)).re := by
    have e : (fun u => (𝓕 (Kc H) (-u) - gC u) * WC u) =
        fun u => 𝓕 (Kc H) (-u) * WC u - gC u * WC u := by ext u; ring
    rw [e, integral_sub iGH iG, Complex.sub_re, h1, h2]
    have hKind : ∀ ξ, Sᶜ.indicator (𝓕 gC) ξ * 𝓕 WC (-ξ) =
        𝓕 gC ξ * 𝓕 WC (-ξ) - Kc H ξ * 𝓕 WC (-ξ) := by
      intro ξ
      have hK : Kc H = S.indicator (𝓕 gC) := rfl
      rw [hK]
      by_cases h : ξ ∈ S
      · rw [indicator_of_notMem (Set.notMem_compl_iff.2 h), indicator_of_mem h]; ring
      · rw [indicator_of_mem (show ξ ∈ Sᶜ from h), indicator_of_notMem h]; ring
    simp_rw [hKind]
    rw [integral_sub iFg iK, Complex.sub_re]; ring
  rw [hdiff, abs_neg]
  -- `|Re ∫ φ| ≤ ∫ ‖φ‖ ≤ ∫ (λ‖ĝ‖² + ‖Ŵ‖²/λ)/2 on Sᶜ`
  have hmeas : MeasurableSet Sᶜ := measurableSet_Icc.compl
  have iA : Integrable fun ξ => ‖𝓕 gC ξ‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm hFg.aestronglyMeasurable).1 hFg
  have iB : Integrable fun ξ => ‖𝓕 WC ξ‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm hFW.aestronglyMeasurable).1 hFW
  have hpt : ∀ ξ, ‖Sᶜ.indicator (𝓕 gC) ξ * 𝓕 WC (-ξ)‖ ≤
      Sᶜ.indicator (fun ξ => (lam * ‖𝓕 gC ξ‖ ^ 2 + ‖𝓕 WC ξ‖ ^ 2 / lam) / 2) ξ := by
    intro ξ
    have hn : ‖𝓕 WC (-ξ)‖ = ‖𝓕 WC ξ‖ := by
      rw [← conj_fourier_real W ξ, Complex.norm_conj]
    by_cases h : ξ ∈ Sᶜ
    · rw [indicator_of_mem h, indicator_of_mem h, norm_mul, hn]
      have ha := norm_nonneg (𝓕 gC ξ)
      have hb := norm_nonneg (𝓕 WC ξ)
      have : 0 ≤ (lam * ‖𝓕 gC ξ‖ - ‖𝓕 WC ξ‖) ^ 2 := sq_nonneg _
      rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
      have e : (lam * ‖𝓕 gC ξ‖ ^ 2 + ‖𝓕 WC ξ‖ ^ 2 / lam) = (lam ^ 2 * ‖𝓕 gC ξ‖ ^ 2 + ‖𝓕 WC ξ‖ ^ 2) / lam := by
        field_simp
      rw [e, le_div_iff₀ hlam]
      nlinarith
    · rw [indicator_of_notMem h, indicator_of_notMem h, zero_mul, norm_zero]
  exact abs_re_integral_tail_le hmeas iA iB hpt

/-! ### The weights as functions of `t = eᵘ` -/

/-- `IF W k`: `W(u) = eᵘ · 1_{[0,2]}(eᵘ) k(eᵘ)` (so `W` is integrable when `k` is continuous). -/
def IF (W k : ℝ → ℝ) : Prop := ∀ u, W u = Real.exp u * (Icc (0 : ℝ) 2).indicator k (Real.exp u)

theorem IF.integrable {W k : ℝ → ℝ} (h : IF W k) (hk : Continuous k) : Integrable W := by
  have e : W = fun u => Real.exp u • (Icc (0 : ℝ) 2).indicator k (Real.exp u) := by
    ext u; rw [h u, smul_eq_mul]
  rw [e, integrable_comp_exp_book]
  exact ((integrable_indicator_iff measurableSet_Icc).2 hk.integrableOn_Icc).integrableOn

theorem IF.sq {W k : ℝ → ℝ} (h : IF W k) : IF (fun u => W u ^ 2) (fun t => t * k t ^ 2) := by
  intro u
  simp only [h u]
  by_cases hm : Real.exp u ∈ Icc (0 : ℝ) 2
  · rw [indicator_of_mem hm, indicator_of_mem hm]; ring
  · rw [indicator_of_notMem hm, indicator_of_notMem hm]; ring

/-- The pieces of `g` in `t = eᵘ`. -/
theorem gL_cases (u : ℝ) : (Real.exp u ≤ 2 ∧ gL u = hP (Real.exp u) ∧
      gL' u = Real.exp u * hP' (Real.exp u) ∧
      gL'' u = Real.exp u * (Real.exp u * hP'' (Real.exp u) + hP' (Real.exp u))) ∨
    (2 < Real.exp u ∧ gL u = 0 ∧ gL' u = 0 ∧ gL'' u = 0) := by
  have he := Real.exp_pos u
  rcases le_or_gt (Real.exp u) 2 with h | h
  · left
    refine ⟨h, hBase_eq_hP he.le h, ?_, ?_⟩
    · rw [gL', hBd, if_pos h]; ring
    · rw [gL'', hBdd, hBd, if_pos h, if_pos h]; ring
  · right
    refine ⟨h, hBase_of_two_le h.le, ?_, ?_⟩
    · rw [gL', hBd, if_neg (not_le.2 h)]; ring
    · rw [gL'', hBdd, hBd, if_neg (not_le.2 h), if_neg (not_le.2 h)]; ring

/-- From the pieces: `W(u) = eᵘ 1_{[0,2]}(eᵘ) k(eᵘ)` when `W(u) = F(eᵘ, g, g', g'')` vanishes with `g`. -/
theorem IF_of_cases {W k : ℝ → ℝ}
    (h1 : ∀ u, Real.exp u ≤ 2 → gL u = hP (Real.exp u) → gL' u = Real.exp u * hP' (Real.exp u) →
      gL'' u = Real.exp u * (Real.exp u * hP'' (Real.exp u) + hP' (Real.exp u)) →
      W u = Real.exp u * k (Real.exp u))
    (h2 : ∀ u, 2 < Real.exp u → gL u = 0 → gL' u = 0 → gL'' u = 0 → W u = 0) : IF W k := by
  intro u
  have he := Real.exp_pos u
  rcases gL_cases u with ⟨h, a, b, c⟩ | ⟨h, a, b, c⟩
  · rw [indicator_of_mem (show Real.exp u ∈ Icc (0 : ℝ) 2 from ⟨he.le, h⟩)]; exact h1 u h a b c
  · rw [indicator_of_notMem (fun hm => by linarith [hm.2]), mul_zero]; exact h2 u h a b c

/-- The `t`-forms (`W(u) = eᵘ k(eᵘ)` on `eᵘ ≤ 2`). -/
noncomputable def k0 (t : ℝ) : ℝ := hP t * t ^ 2 * Real.exp (-t ^ 2)
noncomputable def k0' (t : ℝ) : ℝ :=
  (t * hP' t + hP t * (3 - 2 * t ^ 2)) * t ^ 2 * Real.exp (-t ^ 2)
noncomputable def k0'' (t : ℝ) : ℝ :=
  (t * (t * hP'' t + hP' t) + 2 * (t * hP' t * (3 - 2 * t ^ 2)) +
    hP t * ((3 - 2 * t ^ 2) ^ 2 - 4 * t ^ 2)) * t ^ 2 * Real.exp (-t ^ 2)
noncomputable def k1 (t : ℝ) : ℝ := (t * Real.log t) * (hP t * t * Real.exp (-t ^ 2))
noncomputable def k1' (t : ℝ) : ℝ :=
  k0 t + (t * Real.log t) * ((t * hP' t + hP t * (3 - 2 * t ^ 2)) * t * Real.exp (-t ^ 2))
noncomputable def k1'' (t : ℝ) : ℝ :=
  2 * k0' t + (t * Real.log t) * ((t * (t * hP'' t + hP' t) + 2 * (t * hP' t * (3 - 2 * t ^ 2)) +
    hP t * ((3 - 2 * t ^ 2) ^ 2 - 4 * t ^ 2)) * t * Real.exp (-t ^ 2))

theorem continuous_hP : Continuous hP := by unfold hP; fun_prop
theorem continuous_hPdd : Continuous hP'' := by unfold hP'' pP pP'; fun_prop
theorem continuous_k0 : Continuous k0 := by
  unfold k0; have := continuous_hP; fun_prop
theorem continuous_k0' : Continuous k0' := by
  unfold k0'; have := continuous_hP; have := continuous_hP'; fun_prop
theorem continuous_k0'' : Continuous k0'' := by
  unfold k0''; have := continuous_hP; have := continuous_hP'; have := continuous_hPdd; fun_prop
theorem continuous_k1 : Continuous k1 := by
  unfold k1; have := continuous_hP; exact Real.continuous_mul_log.mul (by fun_prop)
theorem continuous_k1' : Continuous k1' := by
  unfold k1'; have := continuous_hP; have := continuous_hP'
  exact continuous_k0.add (Real.continuous_mul_log.mul (by fun_prop))
theorem continuous_k1'' : Continuous k1'' := by
  unfold k1''; have := continuous_hP; have := continuous_hP'; have := continuous_hPdd
  exact (continuous_const.mul continuous_k0').add (Real.continuous_mul_log.mul (by fun_prop))

theorem IF_W0 : IF W0 k0 := IF_of_cases
  (fun u _ a _ _ => by simp only [W0, Ew, k0, a]; ring)
  (fun u _ a _ _ => by simp only [W0, a, zero_mul])
theorem IF_W0' : IF W0' k0' := IF_of_cases
  (fun u _ a b _ => by simp only [W0', Ew, Ew', k0', a, b]; ring)
  (fun u _ a b _ => by simp only [W0', a, b]; ring)
theorem IF_W0'' : IF W0'' k0'' := IF_of_cases
  (fun u _ a b c => by simp only [W0'', Ew, Ew', Ew'', k0'', a, b, c]; ring)
  (fun u _ a b c => by simp only [W0'', a, b, c]; ring)
theorem IF_W1 : IF W1 k1 := IF_of_cases
  (fun u _ a _ _ => by simp only [W1, W0, Ew, k1, a, Real.log_exp]; ring)
  (fun u _ a _ _ => by simp only [W1, W0, a]; ring)
theorem IF_W1' : IF W1' k1' := IF_of_cases
  (fun u _ a b _ => by simp only [W1', W0, W0', Ew, Ew', k1', k0, a, b, Real.log_exp]; ring)
  (fun u _ a b _ => by simp only [W1', W0, W0', a, b]; ring)
theorem IF_W1'' : IF W1'' k1'' := IF_of_cases
  (fun u _ a b c => by
    simp only [W1'', W0', W0'', Ew, Ew', Ew'', k1'', k0', a, b, c, Real.log_exp]; ring)
  (fun u _ a b c => by simp only [W1'', W0', W0'', a, b, c]; ring)

theorem integrable_W0 : Integrable W0 := IF_W0.integrable continuous_k0
theorem integrable_W0' : Integrable W0' := IF_W0'.integrable continuous_k0'
theorem integrable_W0'' : Integrable W0'' := IF_W0''.integrable continuous_k0''
theorem integrable_W1 : Integrable W1 := IF_W1.integrable continuous_k1
theorem integrable_W1' : Integrable W1' := IF_W1'.integrable continuous_k1'
theorem integrable_W1'' : Integrable W1'' := IF_W1''.integrable continuous_k1''
theorem integrable_W0_sq : Integrable fun u => W0 u ^ 2 :=
  IF_W0.sq.integrable (by have := continuous_k0; fun_prop)
theorem integrable_W1_sq : Integrable fun u => W1 u ^ 2 :=
  IF_W1.sq.integrable (by have := continuous_k1; fun_prop)
theorem integrable_W0''_sq : Integrable fun u => W0'' u ^ 2 :=
  IF_W0''.sq.integrable (by have := continuous_k0''; fun_prop)
theorem integrable_W1''_sq : Integrable fun u => W1'' u ^ 2 :=
  IF_W1''.sq.integrable (by have := continuous_k1''; fun_prop)

theorem continuous_W0 : Continuous W0 :=
  continuous_iff_continuousAt.2 fun u => (hasDerivAt_W0 u).continuousAt
theorem continuous_W1 : Continuous W1 :=
  continuous_iff_continuousAt.2 fun u => (hasDerivAt_W1 u).continuousAt

theorem memLp_W0 : MemLp W0 2 :=
  (memLp_two_iff_integrable_sq continuous_W0.aestronglyMeasurable).2 integrable_W0_sq
theorem memLp_W1 : MemLp W1 2 :=
  (memLp_two_iff_integrable_sq continuous_W1.aestronglyMeasurable).2 integrable_W1_sq

/-! ### `D = g_H − g` and the bounds on its pieces -/

/-- `D(u) = h_H(eᵘ) − g(u)`. -/
noncomputable def Dg (u : ℝ) : ℝ := hH 200 (Real.exp u) - gL u

theorem Dg_C (u : ℝ) : ((Dg u : ℝ) : ℂ) = 𝓕 (Kc 200) (-u) - gC u := by
  have h := hH_eq_fourier_K (H := 200) (by norm_num) (Real.exp_pos u)
  rw [Real.log_exp] at h
  rw [Dg, Complex.ofReal_sub, h, gC]

theorem continuous_gL : Continuous gL :=
  continuous_iff_continuousAt.2 fun u => (hasDerivAt_gL u).continuousAt

theorem continuous_Dg : Continuous Dg := by
  have e : Dg = fun u => (𝓕 (Kc 200) (-u) - gC u).re := by
    ext u; rw [← Dg_C, Complex.ofReal_re]
  rw [e]
  exact Complex.continuous_re.comp (((continuous_fourier_Kc 200).comp continuous_neg).sub
    (Complex.continuous_ofReal.comp continuous_gL))

theorem Dg_sq_eq (u : ℝ) : Dg u ^ 2 = ‖gC u - 𝓕 (Kc 200) (-u)‖ ^ 2 := by
  rw [norm_sub_rev, ← Dg_C, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem integrable_Dg_sq : Integrable fun u => Dg u ^ 2 := by
  have hL2 := memLp_gC.sub (memLp_gH 200)
  have hint : Integrable fun u => ‖gC u - 𝓕 (Kc 200) (-u)‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm hL2.aestronglyMeasurable).1 hL2
  exact hint.congr (Filter.Eventually.of_forall fun u => (Dg_sq_eq u).symm)

theorem integral_Dg_sq_le : ∫ u, Dg u ^ 2 ≤ 368 / 200 ^ 4 := by
  simp_rw [Dg_sq_eq]
  rw [integral_norm_sq_gC_sub]
  exact tail_fourier_gC_le' (by norm_num)

theorem memLp_Dg : MemLp Dg 2 :=
  (memLp_two_iff_integrable_sq continuous_Dg.aestronglyMeasurable).2 integrable_Dg_sq

theorem memLp_gL : MemLp gL 2 :=
  (memLp_two_iff_integrable_sq continuous_gL.aestronglyMeasurable).2 integrable_gL_sq

/-- The cross term against a real weight `W`, as a real integral. -/
theorem cross_eq {W : ℝ → ℝ} :
    (∫ u, (𝓕 (Kc 200) (-u) - gC u) * (W u : ℂ)).re = ∫ u, Dg u * W u := by
  have e : (fun u => (𝓕 (Kc 200) (-u) - gC u) * (W u : ℂ)) = fun u => ((Dg u * W u : ℝ) : ℂ) := by
    ext u; rw [← Dg_C]; push_cast; ring
  rw [e, integral_complex_ofReal, Complex.ofReal_re]

/-- `|∫ D W| ≤ (λ · 368 + M/λ)/(2 H⁴)` when `‖W''‖₂² ≤ M`. -/
theorem abs_integral_Dg_mul_le {W W' W'' : ℝ → ℝ} (hW : ∀ u, HasDerivAt W (W' u) u)
    (hW' : ∀ u, HasDerivAt W' (W'' u) u) (i0 : Integrable W) (i1 : Integrable W')
    (i2 : Integrable W'') (i22 : Integrable fun u => W'' u ^ 2) (m0 : MemLp W 2)
    (c0 : Continuous W) {M : ℝ} (hM : ∫ u, W'' u ^ 2 ≤ M) {lam : ℝ} (hlam : 0 < lam) :
    |∫ u, Dg u * W u| ≤ (lam * 368 + M / lam) / 2 / 200 ^ 4 := by
  rw [← cross_eq]
  refine (abs_cross_le i0 m0 c0 200 hlam).trans ?_
  have hg := tail_fourier_gC_le' (H := 200) (by norm_num)
  have hw := tail_fourier_le_deriv2 hW hW' i0 i1 i2 i22 (H := 200) (by norm_num)
  have hw' : (∫ u, W'' u ^ 2) / 200 ^ 4 ≤ M / 200 ^ 4 := by gcongr
  have h1 := mul_le_mul_of_nonneg_left hg hlam.le
  have h2 := div_le_div_of_nonneg_right (hw.trans hw') hlam.le
  calc (lam * _ + _ / lam) / 2 ≤ (lam * (368 / 200 ^ 4) + M / 200 ^ 4 / lam) / 2 := by gcongr
    _ = (lam * 368 + M / lam) / 2 / 200 ^ 4 := by field_simp

/-- `E(u) ≤ 1/2`. -/
theorem Ew_le (u : ℝ) : Ew u ≤ 1 / 2 := cube_mul_exp_neg_sq_le (Real.exp_pos u).le

theorem Ew_nonneg (u : ℝ) : 0 ≤ Ew u := by unfold Ew; positivity

/-- `|u| E(u) ≤ 0.37`: with `s = eᵘ`, `≤ s² e^{−s²} ≤ 1/e` for `s ≤ 1` and `≤ s⁴e^{−s²}/e ≤ 4/e³`
for `s ≥ 1`. -/
theorem abs_mul_Ew_le (u : ℝ) : |u| * Ew u ≤ 0.37 := by
  have he := Real.exp_one_gt_d9
  set s := Real.exp u with hs
  have hs0 : 0 < s := Real.exp_pos u
  have hE : Ew u = s ^ 3 * Real.exp (-s ^ 2) := rfl
  rcases le_or_gt u 0 with hu | hu
  · -- `|u| = −u ≤ e^{−u}`, so `|u| E ≤ s² e^{−s²} ≤ e^{−1}`
    have h1 : -u ≤ Real.exp (-u) := by have := Real.add_one_le_exp (-u); linarith
    have h2 : Real.exp (-u) * s = 1 := by rw [hs, ← Real.exp_add]; simp
    have h3 : s ^ 2 * Real.exp (-s ^ 2) ≤ Real.exp (-1) := by
      have := Real.add_one_le_exp (s ^ 2 - 1)
      have e1 : Real.exp (s ^ 2 - 1) * Real.exp (-s ^ 2) = Real.exp (-1) := by
        rw [← Real.exp_add]; congr 1; ring
      have := Real.exp_pos (-s ^ 2)
      nlinarith
    have h4 : Real.exp (-1) ≤ 0.37 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]; norm_num; linarith
    rw [abs_of_nonpos hu, hE]
    have hE0 : 0 ≤ s ^ 3 * Real.exp (-s ^ 2) := by positivity
    calc -u * (s ^ 3 * Real.exp (-s ^ 2)) ≤ Real.exp (-u) * (s ^ 3 * Real.exp (-s ^ 2)) :=
          mul_le_mul_of_nonneg_right h1 hE0
      _ = s ^ 2 * Real.exp (-s ^ 2) * (Real.exp (-u) * s) := by ring
      _ = s ^ 2 * Real.exp (-s ^ 2) := by rw [h2, mul_one]
      _ ≤ 0.37 := h3.trans h4
  · -- `u ≤ e^{u−1} = s/e`, so `|u| E ≤ s⁴ e^{−s²}/e ≤ 4/e³`
    have h1 : u ≤ Real.exp (u - 1) := by have := Real.add_one_le_exp (u - 1); linarith
    have h2 : Real.exp (u - 1) = s * Real.exp (-1) := by rw [hs, ← Real.exp_add]; ring_nf
    have h3 : s ^ 4 * Real.exp (-s ^ 2) ≤ 4 * Real.exp (-2) := by
      have h := Real.add_one_le_exp (s ^ 2 / 2 - 1)
      have hp : 0 ≤ s ^ 2 / 2 := by positivity
      have hsq : (s ^ 2 / 2) ^ 2 ≤ Real.exp (s ^ 2 / 2 - 1) ^ 2 := pow_le_pow_left₀ hp (by linarith) 2
      have e1 : Real.exp (s ^ 2 / 2 - 1) ^ 2 * Real.exp (-s ^ 2) = Real.exp (-2) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
      have := Real.exp_pos (-s ^ 2)
      nlinarith
    have h4 : 4 * Real.exp (-2) * Real.exp (-1) ≤ 0.37 := by
      rw [mul_assoc, ← Real.exp_add]
      have : Real.exp (-2 + -1) = (Real.exp 1 ^ 3)⁻¹ := by
        rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; norm_num
      rw [this]
      have : (2.7 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      rw [mul_inv_le_iff₀ (by positivity)]; nlinarith
    rw [abs_of_pos hu, hE]
    have hE0 : 0 ≤ s ^ 3 * Real.exp (-s ^ 2) := by positivity
    calc u * (s ^ 3 * Real.exp (-s ^ 2)) ≤ Real.exp (u - 1) * (s ^ 3 * Real.exp (-s ^ 2)) :=
          mul_le_mul_of_nonneg_right h1 hE0
      _ = s ^ 4 * Real.exp (-s ^ 2) * Real.exp (-1) := by rw [h2]; ring
      _ ≤ 4 * Real.exp (-2) * Real.exp (-1) :=
          mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      _ ≤ 0.37 := h4

/-! ### The `η◦` integrals and the assembly -/

theorem integral_Ioi_etaO_sq_mul (f : ℝ → ℝ) :
    ∫ t in Set.Ioi 0, etaO t ^ 2 * f t = ∫ t in (0:ℝ)..2, P0 t ^ 2 * f t := by
  have e : (fun t => etaO t ^ 2 * f t) = (Icc (0:ℝ) 2).indicator (fun t => P0 t ^ 2 * f t) := by
    ext t; unfold etaO
    by_cases h : t ∈ Icc (0:ℝ) 2
    · rw [indicator_of_mem h, indicator_of_mem h]
    · rw [indicator_of_notMem h, indicator_of_notMem h]; ring
  have hset : Set.Ioi (0:ℝ) ∩ Icc 0 2 = Set.Ioc 0 2 := by
    ext t; simp only [mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
    constructor
    · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, h1.le, h3⟩
  rw [e, setIntegral_indicator measurableSet_Icc, hset, intervalIntegral.integral_of_le (by norm_num)]

theorem exp_sq_eq (s : ℝ) : Real.exp (-s ^ 2) = Real.exp (-s ^ 2 / 2) ^ 2 := by
  rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

theorem integral_gL_mul_W0 : ∫ u, gL u * W0 u = ∫ t in (0:ℝ)..2, P0 t ^ 2 * 1 := by
  have e : (fun u => gL u * W0 u) = fun u => Real.exp u • (etaO (Real.exp u) ^ 2 * 1) := by
    ext u
    rw [smul_eq_mul, etaO_eq (Real.exp_pos u), W0, Ew, gL, exp_sq_eq]; ring
  rw [e, integral_comp_exp_book (fun t => etaO t ^ 2 * 1), integral_Ioi_etaO_sq_mul]

theorem integral_gL_mul_W1 : ∫ u, gL u * W1 u = ∫ t in (0:ℝ)..2, P0 t ^ 2 * Real.log t := by
  have e : (fun u => gL u * W1 u) =
      fun u => Real.exp u • (etaO (Real.exp u) ^ 2 * Real.log (Real.exp u)) := by
    ext u
    rw [smul_eq_mul, etaO_eq (Real.exp_pos u), W1, W0, Ew, gL, exp_sq_eq, Real.log_exp]; ring
  rw [e, integral_comp_exp_book (fun t => etaO t ^ 2 * Real.log t), integral_Ioi_etaO_sq_mul]

/-! ### `‖W₀''‖₂²` and `‖W₁''‖₂²` -/

open TernaryGoldbach.MajorArcs.PolyNum (pH pI continuous_pH integral_pow_mul_pH)

theorem IF.integral {W k : ℝ → ℝ} (h : IF W k) : ∫ u, W u = ∫ t in (0:ℝ)..2, k t := by
  have e : W = fun u => Real.exp u • (Icc (0 : ℝ) 2).indicator k (Real.exp u) := by
    ext u; rw [h u, smul_eq_mul]
  have hset : Set.Ioi (0:ℝ) ∩ Icc 0 2 = Set.Ioc 0 2 := by
    ext t; simp only [mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
    constructor
    · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, h1.le, h3⟩
  rw [e, integral_comp_exp_book ((Icc (0 : ℝ) 2).indicator k), setIntegral_indicator measurableSet_Icc,
    hset, intervalIntegral.integral_of_le (by norm_num)]

/-- The polynomial parts: `k₀' = p₀' X`, `k₀'' = p₀'' X`, `k₁'' = 2 p₀' X + (t log t) q X`,
`X = e^{t−1/2} e^{−t²}`. -/
def L0d : List ℚ := [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (40 : ℚ), (-64 : ℚ), (14 : ℚ), (22 : ℚ), (-13 : ℚ), (2 : ℚ)]
def L0dd : List ℚ := [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (200 : ℚ), (-344 : ℚ), (-46 : ℚ), (318 : ℚ), (-123 : ℚ), (-37 : ℚ), (28 : ℚ), (-4 : ℚ)]
def Lq : List ℚ := [(0 : ℚ), (0 : ℚ), (0 : ℚ), (200 : ℚ), (-344 : ℚ), (-46 : ℚ), (318 : ℚ), (-123 : ℚ), (-37 : ℚ), (28 : ℚ), (-4 : ℚ)]
/-- `t p₀''² = t pH LC`. -/
def LC : List ℚ := [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (40000 : ℚ), (-137600 : ℚ), (99936 : ℚ), (158848 : ℚ), (-265868 : ℚ), (40568 : ℚ), (149096 : ℚ), (-95688 : ℚ), (-8227 : ℚ), (27278 : ℚ), (-8063 : ℚ), (-1088 : ℚ), (1080 : ℚ), (-224 : ℚ), (16 : ℚ)]
/-- `t (8 p₀'² + 2 (1 − t)² q²) = t pH LQ1`. -/
def LQ1 : List ℚ := [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (80000 : ℚ), (-435200 : ℚ), (843072 : ℚ), (-398208 : ℚ), (-925528 : ℚ), (1462048 : ℚ), (-425096 : ℚ), (-687104 : ℚ), (663402 : ℚ), (-108040 : ℚ), (-139636 : ℚ), (84216 : ℚ), (-9582 : ℚ), (-6944 : ℚ), (3088 : ℚ), (-512 : ℚ), (32 : ℚ)]
/-- `t (8 p₀'² + 2 t² (t − 1)² q²) = t pH LQ2`. -/
def LQ2 : List ℚ := [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (92800 : ℚ), (-476160 : ℚ), (872000 : ℚ), (-357504 : ℚ), (-996536 : ℚ), (1481824 : ℚ), (-396904 : ℚ), (-710752 : ℚ), (666546 : ℚ), (-104328 : ℚ), (-141660 : ℚ), (84632 : ℚ), (-9614 : ℚ), (-6944 : ℚ), (3088 : ℚ), (-512 : ℚ), (32 : ℚ)]

theorem k0''_eq (t : ℝ) : k0'' t = pH L0dd t * (Real.exp (t - 1 / 2) * Real.exp (-t ^ 2)) := by
  unfold k0'' hP hP' hP'' pP pP'; simp only [L0dd, pH]; push_cast; ring

theorem k1''_eq (t : ℝ) : k1'' t = 2 * (pH L0d t * (Real.exp (t - 1 / 2) * Real.exp (-t ^ 2))) +
    (t * Real.log t) * (pH Lq t * (Real.exp (t - 1 / 2) * Real.exp (-t ^ 2))) := by
  unfold k1'' k0' hP hP' hP'' pP pP'; simp only [L0d, Lq, pH]; push_cast; ring

theorem X_sq (t : ℝ) : (Real.exp (t - 1 / 2) * Real.exp (-t ^ 2)) ^ 2 = Real.exp (2 * t - 1 - 2 * t ^ 2) := by
  rw [← Real.exp_add, sq, ← Real.exp_add]; congr 1; ring

/-- **`‖W₀''‖₂² ≤ 1000`** (value `35.79`; here `e^{2t−1−2t²} ≤ 1`). -/
theorem W0''_sq_le : ∫ u, W0'' u ^ 2 ≤ 1000 := by
  rw [IF_W0''.sq.integral]
  have hmono : ∫ t in (0:ℝ)..2, t * k0'' t ^ 2 ≤ ∫ t in (0:ℝ)..2, t ^ 1 * pH LC t := by
    refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ fun t ht => ?_
    · exact (continuous_id.mul (continuous_k0''.pow 2)).intervalIntegrable _ _
    · exact ((continuous_pow 1).mul (continuous_pH LC)).intervalIntegrable _ _
    · rw [k0''_eq]
      have hid : t ^ 1 * pH LC t = t * pH L0dd t ^ 2 := by simp only [LC, L0dd, pH]; push_cast; ring
      rw [hid]
      have hX : (Real.exp (t - 1 / 2) * Real.exp (-t ^ 2)) ^ 2 ≤ 1 := by
        rw [X_sq, Real.exp_le_one_iff]; nlinarith [sq_nonneg (t - 1 / 2)]
      have ht0 : 0 ≤ t := ht.1
      calc t * (pH L0dd t * (Real.exp (t - 1 / 2) * Real.exp (-t ^ 2))) ^ 2 =
            t * pH L0dd t ^ 2 * (Real.exp (t - 1 / 2) * Real.exp (-t ^ 2)) ^ 2 := by ring
        _ ≤ t * pH L0dd t ^ 2 * 1 := mul_le_mul_of_nonneg_left hX (by positivity)
        _ = _ := by ring
  have hI := integral_pow_mul_pH 0 2 LC 1
  push_cast at hI
  rw [hI] at hmono
  have hq : (pI 0 2 LC 1 : ℚ) ≤ 1000 := by decide +kernel
  have := (Rat.cast_le (K := ℝ)).2 hq
  push_cast at this
  linarith

/-- `|t log t| ≤ 1 − t` on `[0, 1]`. -/
theorem tlog_sq_le_one {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : (t * Real.log t) ^ 2 ≤ (1 - t) ^ 2 := by
  rcases eq_or_lt_of_le h0 with h | h
  · subst h; simp
  have hl := Real.log_nonpos h0 h1
  have hl2 := Real.one_sub_inv_le_log_of_pos h
  have : t - 1 ≤ t * Real.log t := by
    have := mul_le_mul_of_nonneg_left hl2 h0
    rw [mul_sub, mul_one, mul_inv_cancel₀ h.ne'] at this; linarith
  have : t * Real.log t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0 hl
  nlinarith

/-- `0 ≤ t log t ≤ t (t − 1)` on `[1, 2]`. -/
theorem tlog_sq_le_two {t : ℝ} (h1 : 1 ≤ t) : (t * Real.log t) ^ 2 ≤ (t * (t - 1)) ^ 2 := by
  have h0 : 0 < t := by linarith
  have hl := Real.log_nonneg h1
  have hl2 := Real.log_le_sub_one_of_pos h0
  have a : 0 ≤ t * Real.log t := mul_nonneg h0.le hl
  have b : t * Real.log t ≤ t * (t - 1) := mul_le_mul_of_nonneg_left hl2 h0.le
  nlinarith

theorem k1''_pt (t : ℝ) (ht0 : 0 ≤ t) (P : ℝ) (hP : (t * Real.log t) ^ 2 ≤ P) :
    t * k1'' t ^ 2 ≤ (Real.exp (t - 1 / 2) * Real.exp (-t ^ 2)) ^ 2 *
      (t * (8 * pH L0d t ^ 2 + 2 * P * pH Lq t ^ 2)) := by
  rw [k1''_eq]
  set X := Real.exp (t - 1 / 2) * Real.exp (-t ^ 2)
  set a := pH L0d t
  set b := pH Lq t
  set l := t * Real.log t
  have h1 : (2 * (a * X) + l * (b * X)) ^ 2 ≤ 8 * (a * X) ^ 2 + 2 * (l * (b * X)) ^ 2 := by
    nlinarith [sq_nonneg (2 * (a * X) - l * (b * X))]
  have h2 : 2 * (l * (b * X)) ^ 2 ≤ 2 * (P * (b * X) ^ 2) := by
    have : (l * (b * X)) ^ 2 = l ^ 2 * (b * X) ^ 2 := by ring
    rw [this]; nlinarith [sq_nonneg (b * X)]
  have := mul_le_mul_of_nonneg_left (h1.trans (by linarith : 8 * (a * X) ^ 2 + 2 * (l * (b * X)) ^ 2 ≤
    8 * (a * X) ^ 2 + 2 * (P * (b * X) ^ 2))) ht0
  calc t * (2 * (a * X) + l * (b * X)) ^ 2 ≤ t * (8 * (a * X) ^ 2 + 2 * (P * (b * X) ^ 2)) := this
    _ = X ^ 2 * (t * (8 * a ^ 2 + 2 * P * b ^ 2)) := by ring

theorem LQ1_eq (t : ℝ) : t ^ 1 * pH LQ1 t = t * (8 * pH L0d t ^ 2 + 2 * (1 - t) ^ 2 * pH Lq t ^ 2) := by
  simp only [LQ1, L0d, Lq, pH]; push_cast; ring

theorem LQ2_eq (t : ℝ) :
    t ^ 1 * pH LQ2 t = t * (8 * pH L0d t ^ 2 + 2 * (t * (t - 1)) ^ 2 * pH Lq t ^ 2) := by
  simp only [LQ2, L0d, Lq, pH]; push_cast; ring

/-- `∑_{i<8} rⁱ/i! ≤ eʳ`. -/
def expS (r : ℚ) : ℚ := ∑ i ∈ Finset.range 8, r ^ i / (Nat.factorial i : ℚ)

theorem exp_neg_le {r : ℚ} (hr : 0 ≤ r) : Real.exp (-(r : ℝ)) ≤ (((expS r)⁻¹ : ℚ) : ℝ) := by
  have h := Real.sum_le_exp_of_nonneg (x := (r : ℝ)) (by exact_mod_cast hr) 8
  have he : ((expS r : ℚ) : ℝ) = ∑ i ∈ Finset.range 8, (r : ℝ) ^ i / (Nat.factorial i : ℝ) := by
    simp [expS]
  have hpos : (0 : ℝ) < ((expS r : ℚ) : ℝ) := by
    rw [he, Finset.sum_range_succ']; simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    have : 0 ≤ ∑ i ∈ Finset.range 7, (r : ℝ) ^ (i + 1) / (Nat.factorial (i + 1) : ℝ) :=
      Finset.sum_nonneg fun i _ => by have : (0 : ℝ) ≤ r := by exact_mod_cast hr
                                      positivity
    linarith
  rw [Real.exp_neg, Rat.cast_inv]
  exact inv_anti₀ hpos (he ▸ h)

theorem piece_le {lo hi r : ℚ} {L : List ℚ} (hlohi : (lo : ℝ) ≤ hi) (hr : 0 ≤ r)
    (hexp : ∀ t ∈ Icc (lo : ℝ) hi, 2 * t - 1 - 2 * t ^ 2 ≤ -(r : ℝ))
    (hpt : ∀ t ∈ Icc (lo : ℝ) hi,
      t * k1'' t ^ 2 ≤ (Real.exp (t - 1 / 2) * Real.exp (-t ^ 2)) ^ 2 * (t ^ 1 * pH L t))
    (hnn : ∀ t ∈ Icc (lo : ℝ) hi, 0 ≤ t ^ 1 * pH L t) :
    ∫ t in (lo : ℝ)..hi, t * k1'' t ^ 2 ≤ (((expS r)⁻¹ * pI lo hi L 1 : ℚ) : ℝ) := by
  have hm := exp_neg_le hr
  have hmono : ∫ t in (lo : ℝ)..hi, t * k1'' t ^ 2 ≤
      ∫ t in (lo : ℝ)..hi, (((expS r)⁻¹ : ℚ) : ℝ) * (t ^ 1 * pH L t) := by
    refine intervalIntegral.integral_mono_on hlohi ?_ ?_ fun t ht => ?_
    · exact (continuous_id.mul (continuous_k1''.pow 2)).intervalIntegrable _ _
    · exact (continuous_const.mul ((continuous_pow 1).mul (continuous_pH L))).intervalIntegrable _ _
    · refine (hpt t ht).trans (mul_le_mul_of_nonneg_right ?_ (hnn t ht))
      rw [X_sq]
      exact (Real.exp_le_exp.2 (hexp t ht)).trans hm
  rw [intervalIntegral.integral_const_mul, integral_pow_mul_pH] at hmono
  push_cast at hmono ⊢
  exact hmono

theorem piece_0 : ∫ t in (((0 : ℚ) : ℚ) : ℝ)..(((1 / 4 : ℚ) : ℚ) : ℝ), t * k1'' t ^ 2 ≤
    ((((expS (5 / 8 : ℚ))⁻¹ * pI (0 : ℚ) (1 / 4 : ℚ) LQ1 1 : ℚ)) : ℝ) :=
  piece_le (by norm_num) (by norm_num)
    (fun t ht => by
      push_cast at ht ⊢
      nlinarith [ht.1, ht.2, mul_nonneg (sub_nonneg.2 ht.2) (show (0 : ℝ) ≤ (1 - 1 / 4) - t by linarith [ht.2])])
    (by push_cast; exact (fun t ht => by
      have h0 : (0 : ℝ) ≤ t := le_trans (by norm_num) ht.1
      have h1 : t ≤ 1 := le_trans ht.2 (by norm_num)
      rw [LQ1_eq]; exact k1''_pt t h0 _ (tlog_sq_le_one h0 h1)))
    (by push_cast; exact (fun t ht => by
      have h0 : (0 : ℝ) ≤ t := le_trans (by norm_num) ht.1
      rw [LQ1_eq]; positivity))

theorem piece_1 : ∫ t in (((1 / 4 : ℚ) : ℚ) : ℝ)..(((1 / 2 : ℚ) : ℚ) : ℝ), t * k1'' t ^ 2 ≤
    ((((expS (1 / 2 : ℚ))⁻¹ * pI (1 / 4 : ℚ) (1 / 2 : ℚ) LQ1 1 : ℚ)) : ℝ) :=
  piece_le (by norm_num) (by norm_num)
    (fun t ht => by
      push_cast at ht ⊢
      nlinarith [ht.1, ht.2, mul_nonneg (sub_nonneg.2 ht.2) (show (0 : ℝ) ≤ (1 - 1 / 2) - t by linarith [ht.2])])
    (by push_cast; exact (fun t ht => by
      have h0 : (0 : ℝ) ≤ t := le_trans (by norm_num) ht.1
      have h1 : t ≤ 1 := le_trans ht.2 (by norm_num)
      rw [LQ1_eq]; exact k1''_pt t h0 _ (tlog_sq_le_one h0 h1)))
    (by push_cast; exact (fun t ht => by
      have h0 : (0 : ℝ) ≤ t := le_trans (by norm_num) ht.1
      rw [LQ1_eq]; positivity))

theorem piece_2 : ∫ t in (((1 / 2 : ℚ) : ℚ) : ℝ)..(((3 / 4 : ℚ) : ℚ) : ℝ), t * k1'' t ^ 2 ≤
    ((((expS (1 / 2 : ℚ))⁻¹ * pI (1 / 2 : ℚ) (3 / 4 : ℚ) LQ1 1 : ℚ)) : ℝ) :=
  piece_le (by norm_num) (by norm_num)
    (fun t ht => by
      push_cast at ht ⊢
      nlinarith [ht.1, ht.2, mul_nonneg (sub_nonneg.2 ht.1) (show (0 : ℝ) ≤ t - (1 - 1 / 2) by linarith [ht.1])])
    (by push_cast; exact (fun t ht => by
      have h0 : (0 : ℝ) ≤ t := le_trans (by norm_num) ht.1
      have h1 : t ≤ 1 := le_trans ht.2 (by norm_num)
      rw [LQ1_eq]; exact k1''_pt t h0 _ (tlog_sq_le_one h0 h1)))
    (by push_cast; exact (fun t ht => by
      have h0 : (0 : ℝ) ≤ t := le_trans (by norm_num) ht.1
      rw [LQ1_eq]; positivity))

theorem piece_3 : ∫ t in (((3 / 4 : ℚ) : ℚ) : ℝ)..(((1 : ℚ) : ℚ) : ℝ), t * k1'' t ^ 2 ≤
    ((((expS (5 / 8 : ℚ))⁻¹ * pI (3 / 4 : ℚ) (1 : ℚ) LQ1 1 : ℚ)) : ℝ) :=
  piece_le (by norm_num) (by norm_num)
    (fun t ht => by
      push_cast at ht ⊢
      nlinarith [ht.1, ht.2, mul_nonneg (sub_nonneg.2 ht.1) (show (0 : ℝ) ≤ t - (1 - 3 / 4) by linarith [ht.1])])
    (by push_cast; exact (fun t ht => by
      have h0 : (0 : ℝ) ≤ t := le_trans (by norm_num) ht.1
      have h1 : t ≤ 1 := le_trans ht.2 (by norm_num)
      rw [LQ1_eq]; exact k1''_pt t h0 _ (tlog_sq_le_one h0 h1)))
    (by push_cast; exact (fun t ht => by
      have h0 : (0 : ℝ) ≤ t := le_trans (by norm_num) ht.1
      rw [LQ1_eq]; positivity))

theorem piece_4 : ∫ t in (((1 : ℚ) : ℚ) : ℝ)..(((5 / 4 : ℚ) : ℚ) : ℝ), t * k1'' t ^ 2 ≤
    ((((expS (1 : ℚ))⁻¹ * pI (1 : ℚ) (5 / 4 : ℚ) LQ2 1 : ℚ)) : ℝ) :=
  piece_le (by norm_num) (by norm_num)
    (fun t ht => by
      push_cast at ht ⊢
      nlinarith [ht.1, ht.2, mul_nonneg (sub_nonneg.2 ht.1) (show (0 : ℝ) ≤ t - (1 - 1 / 1) by linarith [ht.1])])
    (by push_cast; exact (fun t ht => by
      have h1 : (1 : ℝ) ≤ t := le_trans (by norm_num) ht.1
      rw [LQ2_eq]; exact k1''_pt t (by linarith) _ (tlog_sq_le_two h1)))
    (by push_cast; exact (fun t ht => by
      have h1 : (1 : ℝ) ≤ t := le_trans (by norm_num) ht.1
      have h0 : (0 : ℝ) ≤ t := by linarith
      rw [LQ2_eq]; positivity))

theorem piece_5 : ∫ t in (((5 / 4 : ℚ) : ℚ) : ℝ)..(((3 / 2 : ℚ) : ℚ) : ℝ), t * k1'' t ^ 2 ≤
    ((((expS (13 / 8 : ℚ))⁻¹ * pI (5 / 4 : ℚ) (3 / 2 : ℚ) LQ2 1 : ℚ)) : ℝ) :=
  piece_le (by norm_num) (by norm_num)
    (fun t ht => by
      push_cast at ht ⊢
      nlinarith [ht.1, ht.2, mul_nonneg (sub_nonneg.2 ht.1) (show (0 : ℝ) ≤ t - (1 - 5 / 4) by linarith [ht.1])])
    (by push_cast; exact (fun t ht => by
      have h1 : (1 : ℝ) ≤ t := le_trans (by norm_num) ht.1
      rw [LQ2_eq]; exact k1''_pt t (by linarith) _ (tlog_sq_le_two h1)))
    (by push_cast; exact (fun t ht => by
      have h1 : (1 : ℝ) ≤ t := le_trans (by norm_num) ht.1
      have h0 : (0 : ℝ) ≤ t := by linarith
      rw [LQ2_eq]; positivity))

theorem piece_6 : ∫ t in (((3 / 2 : ℚ) : ℚ) : ℝ)..(((7 / 4 : ℚ) : ℚ) : ℝ), t * k1'' t ^ 2 ≤
    ((((expS (5 / 2 : ℚ))⁻¹ * pI (3 / 2 : ℚ) (7 / 4 : ℚ) LQ2 1 : ℚ)) : ℝ) :=
  piece_le (by norm_num) (by norm_num)
    (fun t ht => by
      push_cast at ht ⊢
      nlinarith [ht.1, ht.2, mul_nonneg (sub_nonneg.2 ht.1) (show (0 : ℝ) ≤ t - (1 - 3 / 2) by linarith [ht.1])])
    (by push_cast; exact (fun t ht => by
      have h1 : (1 : ℝ) ≤ t := le_trans (by norm_num) ht.1
      rw [LQ2_eq]; exact k1''_pt t (by linarith) _ (tlog_sq_le_two h1)))
    (by push_cast; exact (fun t ht => by
      have h1 : (1 : ℝ) ≤ t := le_trans (by norm_num) ht.1
      have h0 : (0 : ℝ) ≤ t := by linarith
      rw [LQ2_eq]; positivity))

theorem piece_7 : ∫ t in (((7 / 4 : ℚ) : ℚ) : ℝ)..(((2 : ℚ) : ℚ) : ℝ), t * k1'' t ^ 2 ≤
    ((((expS (29 / 8 : ℚ))⁻¹ * pI (7 / 4 : ℚ) (2 : ℚ) LQ2 1 : ℚ)) : ℝ) :=
  piece_le (by norm_num) (by norm_num)
    (fun t ht => by
      push_cast at ht ⊢
      nlinarith [ht.1, ht.2, mul_nonneg (sub_nonneg.2 ht.1) (show (0 : ℝ) ≤ t - (1 - 7 / 4) by linarith [ht.1])])
    (by push_cast; exact (fun t ht => by
      have h1 : (1 : ℝ) ≤ t := le_trans (by norm_num) ht.1
      rw [LQ2_eq]; exact k1''_pt t (by linarith) _ (tlog_sq_le_two h1)))
    (by push_cast; exact (fun t ht => by
      have h1 : (1 : ℝ) ≤ t := le_trans (by norm_num) ht.1
      have h0 : (0 : ℝ) ≤ t := by linarith
      rw [LQ2_eq]; positivity))

theorem pieces_sum : (expS (5 / 8 : ℚ))⁻¹ * pI (0 : ℚ) (1 / 4 : ℚ) LQ1 1 + (expS (1 / 2 : ℚ))⁻¹ * pI (1 / 4 : ℚ) (1 / 2 : ℚ) LQ1 1 + (expS (1 / 2 : ℚ))⁻¹ * pI (1 / 2 : ℚ) (3 / 4 : ℚ) LQ1 1 + (expS (5 / 8 : ℚ))⁻¹ * pI (3 / 4 : ℚ) (1 : ℚ) LQ1 1 + (expS (1 : ℚ))⁻¹ * pI (1 : ℚ) (5 / 4 : ℚ) LQ2 1 + (expS (13 / 8 : ℚ))⁻¹ * pI (5 / 4 : ℚ) (3 / 2 : ℚ) LQ2 1 + (expS (5 / 2 : ℚ))⁻¹ * pI (3 / 2 : ℚ) (7 / 4 : ℚ) LQ2 1 + (expS (29 / 8 : ℚ))⁻¹ * pI (7 / 4 : ℚ) (2 : ℚ) LQ2 1 ≤ 60 := by decide +kernel

/-- **`‖W₁''‖₂² ≤ 60`** (value `8.389`): `(a + b)² ≤ 2a² + 2b²`, `|t log t| ≤ 1 − t` resp. `t(t − 1)`,
and `e^{2t−1−2t²}` bounded on 8 pieces of `[0, 2]`. -/
theorem W1''_sq_le : ∫ u, W1'' u ^ 2 ≤ 60 := by
  rw [IF_W1''.sq.integral]
  have hc : Continuous fun t => t * k1'' t ^ 2 := continuous_id.mul (continuous_k1''.pow 2)
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun t => t * k1'' t ^ 2) volume a b :=
    fun a b => hc.intervalIntegrable a b
  have s0 := intervalIntegral.integral_add_adjacent_intervals (hi (((0 : ℚ) : ℚ) : ℝ) (((1 / 4 : ℚ) : ℚ) : ℝ)) (hi (((1 / 4 : ℚ) : ℚ) : ℝ) ((2 : ℚ) : ℝ))
  have s1 := intervalIntegral.integral_add_adjacent_intervals (hi (((1 / 4 : ℚ) : ℚ) : ℝ) (((1 / 2 : ℚ) : ℚ) : ℝ)) (hi (((1 / 2 : ℚ) : ℚ) : ℝ) ((2 : ℚ) : ℝ))
  have s2 := intervalIntegral.integral_add_adjacent_intervals (hi (((1 / 2 : ℚ) : ℚ) : ℝ) (((3 / 4 : ℚ) : ℚ) : ℝ)) (hi (((3 / 4 : ℚ) : ℚ) : ℝ) ((2 : ℚ) : ℝ))
  have s3 := intervalIntegral.integral_add_adjacent_intervals (hi (((3 / 4 : ℚ) : ℚ) : ℝ) (((1 : ℚ) : ℚ) : ℝ)) (hi (((1 : ℚ) : ℚ) : ℝ) ((2 : ℚ) : ℝ))
  have s4 := intervalIntegral.integral_add_adjacent_intervals (hi (((1 : ℚ) : ℚ) : ℝ) (((5 / 4 : ℚ) : ℚ) : ℝ)) (hi (((5 / 4 : ℚ) : ℚ) : ℝ) ((2 : ℚ) : ℝ))
  have s5 := intervalIntegral.integral_add_adjacent_intervals (hi (((5 / 4 : ℚ) : ℚ) : ℝ) (((3 / 2 : ℚ) : ℚ) : ℝ)) (hi (((3 / 2 : ℚ) : ℚ) : ℝ) ((2 : ℚ) : ℝ))
  have s6 := intervalIntegral.integral_add_adjacent_intervals (hi (((3 / 2 : ℚ) : ℚ) : ℝ) (((7 / 4 : ℚ) : ℚ) : ℝ)) (hi (((7 / 4 : ℚ) : ℚ) : ℝ) ((2 : ℚ) : ℝ))
  have p0 := piece_0
  have p1 := piece_1
  have p2 := piece_2
  have p3 := piece_3
  have p4 := piece_4
  have p5 := piece_5
  have p6 := piece_6
  have p7 := piece_7
  have hs := (Rat.cast_le (K := ℝ)).2 pieces_sum
  push_cast at hs s0 s1 s2 s3 s4 s5 s6 p0 p1 p2 p3 p4 p5 p6 p7 ⊢
  linarith

/-- The four elementary integrals (proved above and in `EtaONum.lean`):
* `∫₀² η◦² = 0.6402059973663522…` and `∫₀² η◦² log t = −0.0210947786988671…`, where
  `η◦ = P0 = (t(2 − t))³ e^{−(t−1)²/2}` ([H] gets the same values with VNODE-LP);
* `‖W₀''‖₂² = 35.790…` and `‖W₁''‖₂² = 8.389…` (bounded here by `1000` and `60`), where
  `W₀(u) = g(u) e^{3u − e^{2u}}`, `W₁ = u W₀` and `g(u) = h(eᵘ)`. -/
theorem etaO_numerics :
    (0.640205997 ≤ ∫ t in (0:ℝ)..2, P0 t ^ 2 * 1 ∧ ∫ t in (0:ℝ)..2, P0 t ^ 2 * 1 ≤ 0.640205998) ∧
    (-0.02109479 ≤ ∫ t in (0:ℝ)..2, P0 t ^ 2 * Real.log t ∧
      ∫ t in (0:ℝ)..2, P0 t ^ 2 * Real.log t ≤ -0.02109477) ∧
    ∫ u, W0'' u ^ 2 ≤ 1000 ∧ ∫ u, W1'' u ^ 2 ≤ 60 :=
  ⟨TernaryGoldbach.MajorArcs.PolyNum.integral_P0_sq, TernaryGoldbach.MajorArcs.PolyNum.integral_P0_sq_log,
    W0''_sq_le, W1''_sq_le⟩

theorem continuous_Ew : Continuous Ew := by unfold Ew; fun_prop

theorem integral_six_add {f1 f2 f3 f4 f5 f6 : ℝ → ℝ} (h1 : Integrable f1) (h2 : Integrable f2)
    (h3 : Integrable f3) (h4 : Integrable f4) (h5 : Integrable f5) (h6 : Integrable f6) :
    ∫ u, (f1 u + f2 u + f3 u + f4 u + f5 u + f6 u) =
      (∫ u, f1 u) + (∫ u, f2 u) + (∫ u, f3 u) + (∫ u, f4 u) + (∫ u, f5 u) + ∫ u, f6 u := by
  have j2 : Integrable fun u => f1 u + f2 u := h1.add h2
  have j3 : Integrable fun u => f1 u + f2 u + f3 u := j2.add h3
  have j4 : Integrable fun u => f1 u + f2 u + f3 u + f4 u := j3.add h4
  have j5 : Integrable fun u => f1 u + f2 u + f3 u + f4 u + f5 u := j4.add h5
  rw [integral_add j5 h6, integral_add j4 h5, integral_add j3 h4, integral_add j2 h3,
    integral_add h1 h2]

/-- `∫₀^∞ η₊² log(xt) dt = ∫ (g + D)² E (log x + u) du`. -/
theorem integral_etaPlus_sq_log_eq {x : ℝ} (hx : 0 < x) :
    ∫ t in Set.Ioi 0, etaPlus t ^ 2 * Real.log (x * t) =
      ∫ u, (gL u + Dg u) ^ 2 * Ew u * (Real.log x + u) := by
  rw [← integral_comp_exp_book]
  congr 1; ext u
  rw [smul_eq_mul, Real.log_mul hx.ne' (Real.exp_pos u).ne', Real.log_exp]
  have hD : gL u + Dg u = hH 200 (Real.exp u) := by unfold Dg; ring
  rw [hD, etaPlus, Ew, exp_sq_eq]; ring

/-- **[H, (9.94)]**: `∫₀^∞ η₊²(t) log(xt) dt = (0.640206 + O*(1.95·10⁻⁶)) log x − 0.021095 + O*(5.3·10⁻⁷)`
for `x ≥ 1`. The errors here are at most `2.6·10⁻⁷ log x + 3.8·10⁻⁷`: the cross terms are
`O(H⁻⁴)` by Parseval (`abs_integral_Dg_mul_le`), not `O(H^{−7/2})` as with [H]'s Cauchy–Schwarz. -/
theorem integral_etaPlus_sq_log {x : ℝ} (hx : 1 ≤ x) :
    |(∫ t in Set.Ioi 0, etaPlus t ^ 2 * Real.log (x * t)) - (0.640206 * Real.log x - 0.021095)| ≤
      1.95e-6 * Real.log x + 5.3e-7 := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, m0, m1⟩ := etaO_numerics
  rw [← integral_gL_mul_W0] at a1 a2
  rw [← integral_gL_mul_W1] at b1 b2
  have hx0 : 0 < x := by linarith
  set L := Real.log x with hL
  have hL0 : 0 ≤ L := Real.log_nonneg hx
  rw [integral_etaPlus_sq_log_eq hx0]
  -- the six pieces
  have iA : Integrable fun u => gL u * W0 u := memLp_gL.integrable_mul memLp_W0
  have iB : Integrable fun u => gL u * W1 u := memLp_gL.integrable_mul memLp_W1
  have iC : Integrable fun u => Dg u * W0 u := memLp_Dg.integrable_mul memLp_W0
  have iD : Integrable fun u => Dg u * W1 u := memLp_Dg.integrable_mul memLp_W1
  have mE : AEStronglyMeasurable (fun u => Dg u ^ 2 * Ew u) :=
    ((continuous_Dg.pow 2).mul continuous_Ew).aestronglyMeasurable
  have iE : Integrable fun u => Dg u ^ 2 * Ew u :=
    Integrable.mono' (integrable_Dg_sq.mul_const (1 / 2)) mE (Filter.Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Ew_nonneg u))]
      exact mul_le_mul_of_nonneg_left (Ew_le u) (sq_nonneg _))
  have mF : AEStronglyMeasurable (fun u => Dg u ^ 2 * Ew u * u) :=
    (((continuous_Dg.pow 2).mul continuous_Ew).mul continuous_id).aestronglyMeasurable
  have hF : ∀ u, |Dg u ^ 2 * Ew u * u| ≤ Dg u ^ 2 * 0.37 := by
    intro u
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (Ew_nonneg u), mul_assoc,
      mul_comm (Ew u)]
    exact mul_le_mul_of_nonneg_left (abs_mul_Ew_le u) (sq_nonneg _)
  have iF : Integrable fun u => Dg u ^ 2 * Ew u * u :=
    Integrable.mono' (integrable_Dg_sq.mul_const 0.37) mF
      (Filter.Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact hF u)
  have hexp : (fun u => (gL u + Dg u) ^ 2 * Ew u * (L + u)) = fun u =>
      L * (gL u * W0 u) + gL u * W1 u + 2 * L * (Dg u * W0 u) + 2 * (Dg u * W1 u) +
        L * (Dg u ^ 2 * Ew u) + Dg u ^ 2 * Ew u * u := by
    ext u; simp only [W0, W1]; ring
  rw [hexp, integral_six_add (iA.const_mul L) iB (iC.const_mul (2 * L)) (iD.const_mul 2)
      (iE.const_mul L) iF,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  -- bounds
  have hD2 := integral_Dg_sq_le
  have hC0 := abs_integral_Dg_mul_le hasDerivAt_W0 hasDerivAt_W0' integrable_W0 integrable_W0'
    integrable_W0'' integrable_W0''_sq memLp_W0 continuous_W0 m0 (lam := 1.6) (by norm_num)
  have hC1 := abs_integral_Dg_mul_le hasDerivAt_W1 hasDerivAt_W1' integrable_W1 integrable_W1'
    integrable_W1'' integrable_W1''_sq memLp_W1 continuous_W1 m1 (lam := 0.4) (by norm_num)
  have hQ0 : |∫ u, Dg u ^ 2 * Ew u| ≤ 368 / 200 ^ 4 / 2 := by
    rw [abs_of_nonneg (integral_nonneg fun u => mul_nonneg (sq_nonneg _) (Ew_nonneg u))]
    calc ∫ u, Dg u ^ 2 * Ew u ≤ ∫ u, Dg u ^ 2 * (1 / 2) :=
          integral_mono iE (integrable_Dg_sq.mul_const _)
            fun u => mul_le_mul_of_nonneg_left (Ew_le u) (sq_nonneg _)
      _ = (∫ u, Dg u ^ 2) / 2 := by rw [MeasureTheory.integral_mul_const]; ring
      _ ≤ 368 / 200 ^ 4 / 2 := by linarith
  have hQ1 : |∫ u, Dg u ^ 2 * Ew u * u| ≤ 0.37 * (368 / 200 ^ 4) := by
    calc |∫ u, Dg u ^ 2 * Ew u * u| ≤ ∫ u, |Dg u ^ 2 * Ew u * u| := abs_integral_le_integral_abs
      _ ≤ ∫ u, Dg u ^ 2 * 0.37 := integral_mono iF.abs (integrable_Dg_sq.mul_const _) hF
      _ = 0.37 * ∫ u, Dg u ^ 2 := by rw [MeasureTheory.integral_mul_const]; ring
      _ ≤ 0.37 * (368 / 200 ^ 4) := by linarith
  set A := ∫ u, gL u * W0 u
  set B := ∫ u, gL u * W1 u
  set C0 := ∫ u, Dg u * W0 u
  set C1 := ∫ u, Dg u * W1 u
  set Q0 := ∫ u, Dg u ^ 2 * Ew u
  set Q1 := ∫ u, Dg u ^ 2 * Ew u * u
  rw [abs_le] at hC0 hC1 hQ0 hQ1 ⊢
  norm_num at hC0 hC1 hQ0 hQ1 a1 a2 b1 b2 ⊢
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hC0.1 hL0, mul_le_mul_of_nonneg_left hC0.2 hL0,
    mul_le_mul_of_nonneg_left hQ0.1 hL0, mul_le_mul_of_nonneg_left hQ0.2 hL0,
    mul_le_mul_of_nonneg_left a1 hL0, mul_le_mul_of_nonneg_left a2 hL0]

end TernaryGoldbach.MajorArcs


