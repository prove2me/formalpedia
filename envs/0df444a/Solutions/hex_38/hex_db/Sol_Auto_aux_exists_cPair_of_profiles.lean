-- Prove2me | solution 1 for Auto.aux_exists_cPair_of_profiles
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:52:08.390117+00:00
-- url     : https://prove2.me/submissions/a91ae528-4681-4c87-8ace-888524e97710

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Theorems.hex_e5.hex_8d.Thm_Auto_exists_real_even_schwartz_fourier_eq

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real Convolution Pointwise
noncomputable section
namespace Auto
theorem _root_.solution
    (c : ℝ) (N : ℕ) (A B : ℝ → ℂ) (hc : 0 < c)
    (hAcompact : HasCompactSupport A) (hAsmooth : ContDiff ℝ (⊤ : ℕ∞) A)
    (hAreal : ∀ xi : ℝ, ∃ r : ℝ, r ∈ Set.Icc (0 : ℝ) 1 ∧ A xi = r)
    (hAeven : ∀ xi : ℝ, A (-xi) = A xi)
    (hAsupport : Function.support A ⊆ Set.Icc (-1 : ℝ) 1)
    (hAone : ∀ xi ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), A xi = 1)
    (hAderiv : ∀ xi ∈ Set.Icc (-1 : ℝ) 1, ∀ m : ℕ, m ≤ N →
      ‖iteratedDeriv m A xi‖ ≤ c)
    (hBcompact : HasCompactSupport B) (hBsmooth : ContDiff ℝ (⊤ : ℕ∞) B)
    (hBreal : ∀ xi : ℝ, ∃ r : ℝ, r ∈ Set.Icc (0 : ℝ) 1 ∧ B xi = r)
    (hBeven : ∀ xi : ℝ, B (-xi) = B xi)
    (hBsupport : Function.support B ⊆ Set.Icc (-1 : ℝ) 1)
    (hBone : ∀ xi ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), B xi = 1)
    (hBderiv : ∀ xi ∈ Set.Icc (-1 : ℝ) 1, ∀ m : ℕ, m ≤ N →
      ‖iteratedDeriv m B xi‖ ≤ c)
    (hpartition : ∀ xi : ℝ, A xi ^ 2 + (1 - B xi) ^ 2 = 1) :
    ∃ phi0 phi1 : SchwartzMap ℝ ℝ, cPair c N phi0 phi1 := by
  obtain ⟨phi0, hphi0, _⟩ := exists_real_even_schwartz_fourier_eq A hAcompact hAsmooth
    (fun xi => by
      rcases hAreal xi with ⟨r, _, hr⟩
      exact ⟨r, hr⟩) hAeven
  obtain ⟨phi1, hphi1, _⟩ := exists_real_even_schwartz_fourier_eq B hBcompact hBsmooth
    (fun xi => by
      rcases hBreal xi with ⟨r, _, hr⟩
      exact ⟨r, hr⟩) hBeven
  have hF0 : FourierTransform.fourier (fun x : ℝ => (phi0 x : ℂ)) = A := by
    funext x
    exact hphi0 x
  have hF1 : FourierTransform.fourier (fun x : ℝ => (phi1 x : ℂ)) = B := by
    funext x
    exact hphi1 x
  refine ⟨phi0, phi1, ?_, ?_, ?_⟩
  · refine ⟨hc, ?_, ?_, ?_, ?_⟩
    · intro xi
      rcases hAreal xi with ⟨r, hr, hAr⟩
      exact ⟨r, hr, by rw [hphi0 xi, hAr]⟩
    · intro xi hxi
      rw [hF0] at hxi
      exact hAsupport hxi
    · intro xi hxi
      rw [hphi0 xi]
      exact hAone xi hxi
    · intro xi hxi m hm
      rw [hF0]
      exact hAderiv xi hxi m hm
  · refine ⟨hc, ?_, ?_, ?_, ?_⟩
    · intro xi
      rcases hBreal xi with ⟨r, hr, hBr⟩
      exact ⟨r, hr, by rw [hphi1 xi, hBr]⟩
    · intro xi hxi
      rw [hF1] at hxi
      exact hBsupport hxi
    · intro xi hxi
      rw [hphi1 xi]
      exact hBone xi hxi
    · intro xi hxi m hm
      rw [hF1]
      exact hBderiv xi hxi m hm
  · intro xi
    rw [hphi0 xi, hphi1 xi]
    exact hpartition xi
end Auto
