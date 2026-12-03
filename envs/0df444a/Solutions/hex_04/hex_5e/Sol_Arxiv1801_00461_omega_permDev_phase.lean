-- Prove2me | solution 1 for Arxiv1801_00461.omega_permDev_phase
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-02T22:04:29.296152+00:00
-- url     : https://prove2.me/submissions/ca66a838-cabf-48c7-aa7c-b4b4d15c7ac0

import Mathlib
import Definitions.hex_02.hex_70.Def_Arxiv1801_00461_Basic
import Theorems.hex_8a.hex_5b.Thm_Arxiv1801_00461_kramers_kronig_omega_permittivity

open MeasureTheory Filter Topology Arxiv1801_00461

private lemma hilbert_eq_of_hasHilbert {f : ℝ → ℝ} {ω v : ℝ} (h : HasHilbert f ω v) :
    hilbert f ω = v :=
  h.2.limUnder_eq

theorem solution (eps0 : ℝ) (heps0 : 0 < eps0) (chi : ℝ → ℝ)
    (hchi : IntegrableOn chi (Set.Ioi 0))
    (hdecay : Tendsto (fun a : ℝ => (a : ℂ) * permDev eps0 chi a) (cocompact ℝ) (𝓝 0)) :
    (∀ ω : ℝ,
      (ω : ℂ) * permDev eps0 chi ω =
          ((ω * (permDev eps0 chi ω).re : ℝ) : ℂ) +
            Complex.I * hilbert (fun a => a * (permDev eps0 chi a).re) ω ∧
      (ω : ℂ) * permDev eps0 chi ω =
          ((-hilbert (fun a => a * (permDev eps0 chi a).im) ω : ℝ) : ℂ) +
            Complex.I * ((ω * (permDev eps0 chi ω).im : ℝ) : ℂ)) ∧
    (∀ ω : ℝ, ω * (permDev eps0 chi ω).re ≠ 0 →
      Real.tan (Complex.arg ((ω : ℂ) * permDev eps0 chi ω)) =
          hilbert (fun a => a * (permDev eps0 chi a).re) ω / (ω * (permDev eps0 chi ω).re) ∧
      Real.tan (Complex.arg ((ω : ℂ) * permDev eps0 chi ω)) =
          -(ω * (permDev eps0 chi ω).im) / hilbert (fun a => a * (permDev eps0 chi a).im) ω) ∧
    (∀ chi' : ℝ → ℝ, IntegrableOn chi' (Set.Ioi 0) →
      Tendsto (fun a : ℝ => (a : ℂ) * permDev eps0 chi' a) (cocompact ℝ) (𝓝 0) →
      ((∀ a : ℝ, a * (permDev eps0 chi' a).re = a * (permDev eps0 chi a).re) ∨
        (∀ a : ℝ, a * (permDev eps0 chi' a).im = a * (permDev eps0 chi a).im)) →
      ∀ ω : ℝ, Complex.arg ((ω : ℂ) * permDev eps0 chi' ω) =
        Complex.arg ((ω : ℂ) * permDev eps0 chi ω)) := by
  have hkk : ∀ ω : ℝ,
      hilbert (fun a => a * (permDev eps0 chi a).re) ω = ω * (permDev eps0 chi ω).im ∧
      hilbert (fun a => a * (permDev eps0 chi a).im) ω = -(ω * (permDev eps0 chi ω).re) := by
    intro ω
    have h := kramers_kronig_omega_permittivity eps0 heps0 chi hchi hdecay ω
    exact ⟨hilbert_eq_of_hasHilbert h.1, hilbert_eq_of_hasHilbert h.2⟩
  refine ⟨?_, ?_, ?_⟩
  · intro ω
    have ⟨h1, h2⟩ := hkk ω
    constructor
    · rw [h1]
      apply Complex.ext <;> simp
    · rw [h2, neg_neg]
      apply Complex.ext <;> simp
  · intro ω hre
    have ⟨h1, h2⟩ := hkk ω
    have htan : Real.tan (Complex.arg ((ω : ℂ) * permDev eps0 chi ω)) =
        (ω * (permDev eps0 chi ω).im) / (ω * (permDev eps0 chi ω).re) := by
      rw [Complex.tan_arg]
      simp [Complex.mul_re, Complex.mul_im]
    constructor
    · rw [htan, h1]
    · rw [htan, h2, neg_div_neg_eq]
  · intro chi' hchi' hdecay' heq ω
    have hkk' := kramers_kronig_omega_permittivity eps0 heps0 chi' hchi' hdecay' ω
    have hkk0 := kramers_kronig_omega_permittivity eps0 heps0 chi hchi hdecay ω
    have hzw : (ω : ℂ) * permDev eps0 chi' ω = (ω : ℂ) * permDev eps0 chi ω := by
      rcases heq with hre | him
      · have hfun : (fun a : ℝ => a * (permDev eps0 chi' a).re) =
            (fun a : ℝ => a * (permDev eps0 chi a).re) := funext hre
        have him_eq : ω * (permDev eps0 chi' ω).im = ω * (permDev eps0 chi ω).im := by
          have h1 := hkk'.1
          rw [hfun] at h1
          exact tendsto_nhds_unique h1.2 hkk0.1.2
        apply Complex.ext
        · simp [Complex.mul_re, hre ω]
        · simp [Complex.mul_im, him_eq]
      · have hfun : (fun a : ℝ => a * (permDev eps0 chi' a).im) =
            (fun a : ℝ => a * (permDev eps0 chi a).im) := funext him
        have hre_eq : ω * (permDev eps0 chi' ω).re = ω * (permDev eps0 chi ω).re := by
          have h2 := hkk'.2
          rw [hfun] at h2
          have hneg := tendsto_nhds_unique h2.2 hkk0.2.2
          linarith
        apply Complex.ext
        · simp [Complex.mul_re, hre_eq]
        · simp [Complex.mul_im, him ω]
    rw [hzw]
