-- Prove2me | solution 1 for Young.Hybrid.norm_wHat_mul_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:56:49.661832+00:00
-- url     : https://prove2.me/submissions/537cc80c-8c39-4e5b-8dea-a6b39a6b76ea

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Theorems.hex_0b.hex_1f.Thm_Young_Hybrid_norm_fourier_le_integral_norm
import Mathlib

/-!
# Decay of the Fourier weight `W_T(L) = ∫ w(|t|/T) e^{itL} dt` (blueprint, Prop. 5.5, Step 5)

`norm_wHat_mul_pow_le`: for every `n` there is `C` with `|W_T(L)| |L|^n ≤ C T^{1-n}` for all
`T > 0` and `L`, that is `W_T(L) ≪_n T (1 + T|L|)^{-n}`. This is the paper's rapid decay of
`ŵ`, used to truncate `|log(m₁/m₂)| ≤ T^{-1} (QkTN)^ε` in `S_∞`.

The proof writes `w(|t|/T) = h(t/T)` with `h(u) = w(u) + w(-u)`, which is smooth because `w`
vanishes near `0`, and uses `𝓕(g^{(n)})(x) = (2πix)^n 𝓕g(x)` (`fourier_iteratedDeriv`).
-/

open MeasureTheory Complex FourierTransform
open scoped ContDiff

namespace Young.Hybrid



theorem contDiff_wEven (w : YWeight) : ContDiff ℝ ∞ (wEven w) := by
  unfold wEven
  exact ofRealCLM.contDiff.comp (w.smooth.add (w.smooth.comp contDiff_neg))

theorem hasCompactSupport_wEven (w : YWeight) : HasCompactSupport (wEven w) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -2) (b := 2)) fun u hu ↦ ?_
  have h1 : w.w u = 0 := by
    by_contra h; have := w.supp _ h
    exact hu ⟨by linarith [this.1], this.2.le⟩
  have h2 : w.w (-u) = 0 := by
    by_contra h; have := w.supp _ h
    exact hu ⟨by linarith [this.2], by linarith [this.1]⟩
  simp [wEven, h1, h2]

theorem w_abs_eq (w : YWeight) (x : ℝ) : w.w |x| = w.w x + w.w (-x) := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
    have : w.w (-x) = 0 := by
      by_contra h'; have := (w.supp _ h').1; linarith
    rw [this, add_zero]
  · rw [abs_of_nonpos h]
    have : w.w x = 0 := by
      by_contra h'; have := (w.supp _ h').1; linarith
    rw [this, zero_add]

theorem wHat_eq_fourier (w : YWeight) {T : ℝ} (hT : 0 < T) (L : ℝ) :
    wHat w T L = 𝓕 (fun t ↦ wEven w (T⁻¹ * t)) (-L / (2 * Real.pi)) := by
  rw [Real.fourier_real_eq_integral_exp_smul, wHat]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only [smul_eq_mul, wEven]
  rw [mul_comm]
  congr 1
  · congr 2
    field_simp
  · congr 1
    rw [show |t| / T = |t / T| by rw [abs_div, abs_of_pos hT], w_abs_eq, div_eq_inv_mul]



end Young.Hybrid



open MeasureTheory Complex FourierTransform
open scoped ContDiff
open Young
open Young.Hybrid

/-- **Rapid decay of `W_T`**: `|W_T(L)| |L|^n ≤ C T^{1-n}`. -/
theorem solution (w : YWeight) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 0 < T → ∀ L : ℝ, ‖wHat w T L‖ * |L| ^ n ≤ C * T / T ^ n := by
  set C := ∫ u, ‖iteratedDeriv n (wEven w) u‖
  refine ⟨C, integral_nonneg fun _ ↦ norm_nonneg _, fun T hT L ↦ ?_⟩
  set g : ℝ → ℂ := fun t ↦ wEven w (T⁻¹ * t) with hg
  have hgs : ContDiff ℝ ∞ g := (contDiff_wEven w).comp (contDiff_const.mul contDiff_id)
  have hgc : HasCompactSupport g :=
    (hasCompactSupport_wEven w).comp_homeomorph (Homeomorph.mulLeft₀ T⁻¹ (inv_ne_zero hT.ne'))
  have hint : ∀ m : ℕ, (m : ℕ∞) ≤ (⊤ : ℕ∞) → Integrable (iteratedDeriv m g) := fun m _ ↦
    (hgs.continuous_iteratedDeriv m (by exact_mod_cast le_top)).integrable_of_hasCompactSupport
      (by
        change HasCompactSupport (fun x ↦ iteratedFDeriv ℝ m g x fun _ ↦ 1)
        exact (hgc.iteratedFDeriv m).comp_left
          (g := fun A : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ ℝ) ℂ ↦ A fun _ ↦ 1)
          (ContinuousMultilinearMap.zero_apply _))
  have hF := Real.fourier_iteratedDeriv (N := ⊤) (n := n) (by exact_mod_cast hgs)
    (fun m hm ↦ hint m hm) (by exact_mod_cast le_top)
  have h1 := congrFun hF (-L / (2 * Real.pi))
  have h2 := Young.Hybrid.norm_fourier_le_integral_norm (iteratedDeriv n g) (-L / (2 * Real.pi))
  rw [h1, norm_smul, ← wHat_eq_fourier w hT] at h2
  have h3 : ‖(2 * (Real.pi : ℂ) * I * ((-L / (2 * Real.pi) : ℝ) : ℂ)) ^ n‖ = |L| ^ n := by
    rw [norm_pow]
    congr 1
    have : (2 * (Real.pi : ℂ) * I * ((-L / (2 * Real.pi) : ℝ) : ℂ)) = -(L : ℂ) * I := by
      push_cast; field_simp
    rw [this, norm_mul, norm_I, mul_one, norm_neg, norm_real, Real.norm_eq_abs]
  rw [h3, mul_comm] at h2
  refine h2.trans (le_of_eq ?_)
  have h4 : iteratedDeriv n g = fun t ↦ T⁻¹ ^ n • iteratedDeriv n (wEven w) (T⁻¹ * t) :=
    iteratedDeriv_comp_const_smul ((contDiff_wEven w).of_le (mod_cast le_top)) T⁻¹
  rw [h4]
  simp only [norm_smul, norm_pow, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hT)]
  rw [integral_const_mul, Measure.integral_comp_mul_left
    (fun u ↦ ‖iteratedDeriv n (wEven w) u‖) T⁻¹, inv_inv, abs_of_pos hT, smul_eq_mul, inv_pow]
  field_simp
  rfl
