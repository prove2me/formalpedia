-- Prove2me | solution 1 for Young.Hybrid.exists_bound_fSep
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:03:27.068268+00:00
-- url     : https://prove2.me/submissions/38c82a54-1727-45be-9f45-b23c709afd7a

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Theorems.hex_47.hex_dc.Thm_Young_Hybrid_exists_bound_iteratedFDeriv_of_hasCompactSupport
import Theorems.hex_b3.hex_9f.Thm_Young_Hybrid_exists_bound_psiSep
import Theorems.hex_77.hex_dc.Thm_Young_Hybrid_norm_iteratedFDeriv_gSep_le
import Theorems.hex_31.hex_50.Thm_Young_Hybrid_psiSep_eq_zero_of_lt
import Mathlib

/-!
# Separation of variables (blueprint, Lemma 5.2′, stage 5): the Fourier tools

A weight `F(m₁, m₂)` that couples `m₁` and `m₂` is separated by Fourier inversion in the log
variables. We work on `ℂ ≅ ℝ²` as a real inner product space, with `⟪w, z⟫ = w.re z.re + w.im z.im`.

* `fourier_inversion_of_compact`: a smooth compactly supported `f : ℂ → ℂ` satisfies
  `f z = ∫ e(⟪w, z⟫) 𝓕f(w) dw`, with `𝓕f` integrable.
* `one_add_norm_pow_mul_norm_fourier_le`: `(1 + ‖w‖)^4 ‖𝓕f(w)‖ ≤ 136 ∑_{j ≤ 4} ∫ ‖D^j f‖`.
* `integral_norm_le_of_support`: if `‖g‖ ≤ B` and `g` vanishes off a set `S` of finite measure,
  then `∫ ‖g‖ ≤ vol(S) B`.

The weight of the blueprint, `v(m₂/M) ω₀((m₁-m₂)/V) ((m₁-m₂)/V)^{s-1}`, is `fSep` at the point
`ptSep M V m₁ m₂ = log(m₂/M) + iζ`, `ζ = (log(m₁/m₂) - log(1 + R/16))/min(R, 1)`, `R = V/M`
(`fSep_ptSep`). In these coordinates the weight is supported in a fixed box and all its
derivatives up to order 4 are `≪ (1 + |s|)^4`, uniformly in `M`, `V` (`exists_bound_fSep`). So:

* `separation`: `fSep = 𝓕⁻(𝓕 fSep)`, `𝓕 fSep` is integrable, and
  `(1 + ‖w‖)^4 |𝓕 fSep(w)| ≤ C (1 + |s|)^4` for `0 ≤ Re s ≤ 2`.

Since `e(⟪w, ptSep⟫) = (m₂/M)^{2πi w.re} ((m₁/m₂)/(1 + R/16))^{2πi w.im / L}`, this writes the
weight as `∫ H(w) m₂^{iu} (m₁/m₂)^{iτ} dw` with `u = 2π w.re`, `τ = 2π w.im/L` and
`|H| = |𝓕 fSep|`. This is the blueprint's Lemma 5.2′, with `U = 1/L` for the τ-scale; the
`ŵ(T log(m₁/m₂))` factor is kept as the original `t`-integral instead of being folded into the
weight.
-/

open MeasureTheory Set Complex FourierTransform Filter Topology
open scoped ContDiff

namespace Young.Hybrid











/-! ### The separated weight

With `R = V/M` and `L = min(R, 1)`, put `x = log(m₂/M)` and `ζ = (log(m₁/m₂) - log(1 + R/16))/L`.
Then `(m₁ - m₂)/V = e^x h(ζ)` with `h(ζ) = ((1 + R/16) e^{Lζ} - 1)/R`, and the weight
`v(m₂/M) ω₀((m₁-m₂)/V) ((m₁-m₂)/V)^{s-1}` becomes `fSep(x + iζ)`, a smooth function supported in a
fixed box whose derivatives are `≪ (1 + |s|)^4`, uniformly in `M`, `V` and `T`. -/





theorem contDiff_hSep (R : ℝ) : ContDiff ℝ ∞ (hSep R) := by
  unfold hSep
  fun_prop

theorem contDiff_gSep (R : ℝ) : ContDiff ℝ ∞ (gSep R) := by
  unfold gSep
  exact (Real.contDiff_exp.comp reCLM.contDiff).mul ((contDiff_hSep R).comp imCLM.contDiff)





theorem norm_iteratedFDeriv_comp_reCLM_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : ℝ → F} (hφ : ContDiff ℝ ∞ φ) (i : ℕ) (z : ℂ) :
    ‖iteratedFDeriv ℝ i (φ ∘ reCLM) z‖ ≤ ‖iteratedFDeriv ℝ i φ z.re‖ := by
  rw [reCLM.iteratedFDeriv_comp_right hφ z (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans (le_of_eq ?_)
  simp [reCLM_norm]







theorem contDiff_expSep (s : ℂ) : ContDiff ℝ ∞ (expSep s) := by
  unfold expSep
  exact Complex.contDiff_exp.comp ((contDiff_const.mul ofRealCLM.contDiff))











theorem contDiff_psiSep {ω₀ : ℝ → ℝ} (hω₀ : ContDiff ℝ ∞ ω₀) (hω : tsupport ω₀ ⊆ Icc (1 / 2) 2)
    (s : ℂ) : ContDiff ℝ ∞ (psiSep ω₀ s) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  rcases lt_or_ge 0 y with hy | hy
  · unfold psiSep
    refine (ofRealCLM.contDiff.comp hω₀).contDiffAt.mul ?_
    exact (contDiff_expSep s).contDiffAt.comp y (Real.contDiffAt_log.2 hy.ne')
  · have hev : psiSep ω₀ s =ᶠ[𝓝 y] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds (show y < 1 / 2 by linarith)] with x hx
      exact psiSep_eq_zero_of_lt hω s fun h ↦ absurd h.1 (not_le.2 hx)
    exact contDiffAt_const.congr_of_eventuallyEq hev

theorem tsupport_psiSep_subset {ω₀ : ℝ → ℝ} (hω : tsupport ω₀ ⊆ Icc (1 / 2) 2) (s : ℂ) :
    tsupport (psiSep ω₀ s) ⊆ Icc (1 / 2) 2 := by
  refine closure_minimal (fun y hy ↦ ?_) isClosed_Icc
  by_contra h
  exact hy (psiSep_eq_zero_of_lt hω s h)









theorem vExp_eq_zero {v : ℝ → ℝ} (hv : tsupport v ⊆ Icc (1 / 2) 8) {x : ℝ}
    (hx : x ∉ Icc (Real.log (1 / 2)) (Real.log 8)) : vExp v x = 0 := by
  unfold vExp
  rw [image_eq_zero_of_notMem_tsupport (f := v), Complex.ofReal_zero]
  intro h
  have h' := hv h
  apply hx
  constructor
  · rw [← Real.log_exp x]; exact Real.log_le_log (by norm_num) h'.1
  · rw [← Real.log_exp x]; exact Real.log_le_log (Real.exp_pos x) h'.2

theorem tsupport_vExp_subset {v : ℝ → ℝ} (hv : tsupport v ⊆ Icc (1 / 2) 8) :
    tsupport (vExp v) ⊆ Icc (Real.log (1 / 2)) (Real.log 8) := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_Icc
  by_contra h
  exact hx (vExp_eq_zero hv h)

theorem contDiff_vExp {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (vExp v) :=
  ofRealCLM.contDiff.comp (hv.comp Real.contDiff_exp)

theorem fSep_eq (v ω₀ : ℝ → ℝ) (R : ℝ) (s : ℂ) :
    fSep v ω₀ R s = fun z ↦ (vExp v ∘ reCLM) z * (psiSep ω₀ s ∘ gSep R) z := rfl

























end Young.Hybrid



open MeasureTheory Set Complex FourierTransform Filter Topology
open scoped ContDiff
open Young
open Young.Hybrid

/-- **`‖D^j fSep‖ ≤ C (1 + |s|)^4`** for `j ≤ 4`, uniformly in `R > 0` and `0 ≤ Re s ≤ 2`. -/
theorem solution {v ω₀ : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (hvs : tsupport v ⊆ Icc (1 / 2) 8)
    (hω₀ : ContDiff ℝ ∞ ω₀) (hω : tsupport ω₀ ⊆ Icc (1 / 2) 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 2 → ∀ j ≤ 4, ∀ z,
      ‖iteratedFDeriv ℝ j (fSep v ω₀ R s) z‖ ≤ C * (1 + ‖s‖) ^ 4 := by
  have hvc : HasCompactSupport (vExp v) :=
    HasCompactSupport.intro isCompact_Icc fun x hx ↦ vExp_eq_zero hvs hx
  obtain ⟨Cv, hCv0, hCv⟩ := Young.Hybrid.exists_bound_iteratedFDeriv_of_hasCompactSupport hvc (contDiff_vExp hv) 4
  obtain ⟨Cψ, hCψ0, hCψ⟩ := exists_bound_psiSep hω₀ hω
  refine ⟨16 * (Cv * (24 * Cψ * 80 ^ 4)), by positivity, ?_⟩
  intro R hR s hs0 hs2 j hj z
  set A := vExp v ∘ reCLM
  set B := psiSep ω₀ s ∘ gSep R
  have hA : ContDiff ℝ ∞ A := (contDiff_vExp hv).comp reCLM.contDiff
  have hB : ContDiff ℝ ∞ B := (contDiff_psiSep hω₀ hω s).comp (contDiff_gSep R)
  have hS1 : 0 ≤ (1 + ‖s‖) ^ 4 := by positivity
  have hterm : ∀ a b, a ≤ 4 → b ≤ 4 →
      ‖iteratedFDeriv ℝ a A z‖ * ‖iteratedFDeriv ℝ b B z‖ ≤
        Cv * (24 * Cψ * 80 ^ 4 * (1 + ‖s‖) ^ 4) := by
    intro a b ha hb
    by_cases hAz : iteratedFDeriv ℝ a A z = 0
    · rw [hAz, norm_zero, zero_mul]; positivity
    by_cases hBz : iteratedFDeriv ℝ b B z = 0
    · rw [hBz, norm_zero, mul_zero]; positivity
    have hzA : z ∈ tsupport A := support_iteratedFDeriv_subset a hAz
    have hzB : z ∈ tsupport B := support_iteratedFDeriv_subset b hBz
    have hx : z.re ∈ Icc (Real.log (1 / 2)) (Real.log 8) :=
      tsupport_vExp_subset hvs (tsupport_comp_subset_preimage (vExp v) reCLM.continuous hzA)
    have hg : gSep R z ∈ Icc (1 / 2 : ℝ) 2 :=
      tsupport_psiSep_subset hω s
        (tsupport_comp_subset_preimage (psiSep ω₀ s) (contDiff_gSep R).continuous hzB)
    have hex : Real.exp z.re ∈ Icc (1 / 2 : ℝ) 8 := by
      constructor
      · rw [← Real.exp_log (show (0 : ℝ) < 1 / 2 by norm_num)]; exact Real.exp_le_exp.2 hx.1
      · rw [← Real.exp_log (show (0 : ℝ) < 8 by norm_num)]; exact Real.exp_le_exp.2 hx.2
    have hpos := Real.exp_pos z.re
    have hh0 : 0 ≤ hSep R z.im := by
      have := hg.1
      unfold gSep at this
      by_contra hc
      push Not at hc
      nlinarith
    have hh4 : hSep R z.im ≤ 4 := by
      have := hg.2
      unfold gSep at this
      by_contra hc
      push Not at hc
      have : 1 / 2 * 4 < Real.exp z.re * hSep R z.im :=
        mul_lt_mul' hex.1 hc (by norm_num) hpos
      linarith
    have hAb : ‖iteratedFDeriv ℝ a A z‖ ≤ Cv :=
      (norm_iteratedFDeriv_comp_reCLM_le (contDiff_vExp hv) a z).trans (hCv a ha _)
    have hBb : ‖iteratedFDeriv ℝ b B z‖ ≤ 24 * Cψ * 80 ^ 4 * (1 + ‖s‖) ^ 4 := by
      have := norm_iteratedFDeriv_comp_le (n := b) (N := ∞) (contDiff_psiSep hω₀ hω s)
        (contDiff_gSep R) (by exact_mod_cast le_top) z (C := Cψ * (1 + ‖s‖) ^ 4) (D := 80)
        (fun i hi ↦ hCψ s hs0 hs2 i (hi.trans hb) _)
        (fun i hi1 _ ↦ norm_iteratedFDeriv_gSep_le hR hex.2 hh0 hh4 hi1)
      refine this.trans ?_
      have hfac : (b.factorial : ℝ) ≤ 24 := by
        have : b.factorial ≤ (4 : ℕ).factorial := Nat.factorial_le hb
        exact_mod_cast this.trans (by decide)
      have h80 : (80 : ℝ) ^ b ≤ 80 ^ 4 := pow_le_pow_right₀ (by norm_num) hb
      have hC : 0 ≤ Cψ * (1 + ‖s‖) ^ 4 := by positivity
      calc (b.factorial : ℝ) * (Cψ * (1 + ‖s‖) ^ 4) * 80 ^ b
          ≤ 24 * (Cψ * (1 + ‖s‖) ^ 4) * 80 ^ 4 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hfac hC) h80 (by positivity) (by positivity)
        _ = 24 * Cψ * 80 ^ 4 * (1 + ‖s‖) ^ 4 := by ring
    exact mul_le_mul hAb hBb (norm_nonneg _) hCv0
  rw [fSep_eq]
  refine (norm_iteratedFDeriv_mul_le hA hB z (by exact_mod_cast le_top)).trans ?_
  calc ∑ a ∈ Finset.range (j + 1), (j.choose a : ℝ) * ‖iteratedFDeriv ℝ a A z‖ *
        ‖iteratedFDeriv ℝ (j - a) B z‖
      ≤ ∑ a ∈ Finset.range (j + 1), (j.choose a : ℝ) * (Cv * (24 * Cψ * 80 ^ 4 * (1 + ‖s‖) ^ 4)) := by
        refine Finset.sum_le_sum fun a ha ↦ ?_
        have ha' : a ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hterm a (j - a) (ha'.trans hj) ((Nat.sub_le _ _).trans hj))
          (by positivity)
    _ = 2 ^ j * (Cv * (24 * Cψ * 80 ^ 4 * (1 + ‖s‖) ^ 4)) := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose j
    _ ≤ 16 * (Cv * (24 * Cψ * 80 ^ 4 * (1 + ‖s‖) ^ 4)) := by
        have : (2 : ℝ) ^ j ≤ 16 := by
          calc (2 : ℝ) ^ j ≤ 2 ^ 4 := pow_le_pow_right₀ (by norm_num) hj
            _ = 16 := by norm_num
        exact mul_le_mul_of_nonneg_right this (by positivity)
    _ = 16 * (Cv * (24 * Cψ * 80 ^ 4)) * (1 + ‖s‖) ^ 4 := by ring
