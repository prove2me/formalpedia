-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.lemma_1_10_3_p01
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:34:15.086452+00:00
-- url     : https://prove2.me/submissions/52483065-273d-4692-ba8d-1fa8ca452cec

import Definitions.hex_c6.hex_95.Def_RamanujanLostNotebook_PartI_ch01_ch1CubeRoot
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.lemma_1_10_3_p01`

Title: Conjugation of principal cube roots.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Lemma 1.10.3, p. 46, unnumbered.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (a b c d : ℝ) (hcut : b ≠ 0 ∨ 0 ≤ a) (h : ch1CubeRoot ((a : ℂ) + (b : ℂ) * Complex.I) = (c : ℂ) + (d : ℂ) * Complex.I) :
    ch1CubeRoot ((a : ℂ) - (b : ℂ) * Complex.I) = (c : ℂ) - (d : ℂ) * Complex.I := by
  have harg : (((a : ℂ) + (b : ℂ) * Complex.I)).arg ≠ Real.pi := by
    intro he
    have hh := Complex.arg_eq_pi_iff.mp he
    have ha : a < 0 := by simpa [Complex.mul_re] using hh.1
    have hb : b = 0 := by simpa [Complex.mul_im] using hh.2
    rcases hcut with hb' | ha'
    · exact hb' hb
    · exact (not_lt_of_ge ha') ha
  have hc (x y : ℝ) :
      starRingEnd ℂ ((x : ℂ) + (y : ℂ) * Complex.I) =
        (x : ℂ) - (y : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  have he : starRingEnd ℂ (1 / 3 : ℂ) = (1 / 3 : ℂ) := by
    have hthree : starRingEnd ℂ (3 : ℂ) = 3 := by
      first
      | exact map_ofNat (starRingEnd ℂ) 3
      | apply Complex.ext <;> norm_num
      | simpa using hc 3 0
    simp [hthree]
  unfold ch1CubeRoot at h ⊢
  rw [← hc a b, Complex.conj_cpow _ _ harg, he, h, hc c d]
