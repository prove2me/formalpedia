-- Prove2me | solution 1 for Arxiv2507_18491.psi_tilde_reaction_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @jdenwood
-- created : 2026-11-30T03:14:10.078103+00:00
-- url     : https://prove2.me/submissions/e88a9671-599b-4b5f-b158-b18a2011d6eb

import Mathlib
import Definitions.hex_6c.hex_7d.Def_Arxiv2507_18491_Basic

open MeasureTheory Filter Topology

namespace Sol_FMM_psitilde
open Arxiv2507_18491

lemma hd_exp (A c : ℂ) (f : ℝ → ℂ) (hf : ∀ w : ℝ, f w = Complex.exp (A + c * (w : ℂ))) (x : ℝ) :
    HasDerivAt f (c * f x) x := by
  have hfe : f = fun w : ℝ => Complex.exp (A + c * (w : ℂ)) := funext hf
  subst hfe
  have h1 : HasDerivAt (fun w : ℝ => A + c * (w : ℂ)) (c * 1) x :=
    ((hasDerivAt_id x).ofReal_comp.const_mul c).const_add A
  have h2 := h1.cexp
  convert h2 using 1
  ring

/-- Derivative of the exponentials `Zfun` in the source height `z'`. -/
lemma hasDerivAt_Zfun_src (k : ℕ → ℝ) (d : ℕ → ℝ) (l l' : ℕ) (a b : Dir) (krho z z' : ℝ) :
    HasDerivAt (fun w => Zfun k d l l' a b krho z w)
      ((sgnS l' l' b : ℂ) * (Complex.I * vkz (k l') krho) * Zfun k d l l' a b krho z z') z' := by
  set kz := vkz (k l) krho
  set kz' := vkz (k l') krho
  cases a <;> cases b
  · -- false false
    by_cases h : l ≤ l'
    · have := hd_exp (Complex.I * (kz * Arxiv2507_18491.refl d (l - 1) z - kz' * (2 * d l')))
        (Complex.I * kz') (fun w => Zfun k d l l' false false krho z w) (by
          intro w; simp only [Zfun, h, if_true, Arxiv2507_18491.refl]; congr 1; push_cast; ring) z'
      simpa [sgnS] using this
    · have := hd_exp (Complex.I * (- kz * z))
        (Complex.I * kz') (fun w => Zfun k d l l' false false krho z w) (by
          intro w; simp only [Zfun, h, if_false]; congr 1; ring) z'
      simpa [sgnS] using this
  · -- false true
    by_cases h : l < l'
    · have := hd_exp (Complex.I * (kz * Arxiv2507_18491.refl d (l - 1) z))
        (-(Complex.I * kz')) (fun w => Zfun k d l l' false true krho z w) (by
          intro w; simp only [Zfun, h, if_true]; congr 1; ring) z'
      simpa [sgnS] using this
    · have := hd_exp (Complex.I * (kz' * (2 * d (l' - 1)) - kz * z))
        (-(Complex.I * kz')) (fun w => Zfun k d l l' false true krho z w) (by
          intro w; simp only [Zfun, h, if_false, Arxiv2507_18491.refl]; congr 1; push_cast; ring) z'
      simpa [sgnS] using this
  · -- true false
    by_cases h : l ≤ l'
    · have := hd_exp (Complex.I * (kz * z - kz' * (2 * d l')))
        (Complex.I * kz') (fun w => Zfun k d l l' true false krho z w) (by
          intro w; simp only [Zfun, h, if_true, Arxiv2507_18491.refl]; congr 1; push_cast; ring) z'
      simpa [sgnS] using this
    · have := hd_exp (Complex.I * (- kz * Arxiv2507_18491.refl d l z))
        (Complex.I * kz') (fun w => Zfun k d l l' true false krho z w) (by
          intro w; simp only [Zfun, h, if_false]; congr 1; ring) z'
      simpa [sgnS] using this
  · -- true true
    by_cases h : l < l'
    · have := hd_exp (Complex.I * (kz * z))
        (-(Complex.I * kz')) (fun w => Zfun k d l l' true true krho z w) (by
          intro w; simp only [Zfun, h, if_true]; congr 1; ring) z'
      simpa [sgnS] using this
    · have := hd_exp (Complex.I * (kz' * (2 * d (l' - 1)) - kz * Arxiv2507_18491.refl d l z))
        (-(Complex.I * kz')) (fun w => Zfun k d l l' true true krho z w) (by
          intro w; simp only [Zfun, h, if_false, Arxiv2507_18491.refl]; congr 1; push_cast; ring) z'
      simpa [sgnS] using this

end Sol_FMM_psitilde

open Arxiv2507_18491 Sol_FMM_psitilde in
theorem solution (omega : ℝ) (epsL muL : ℕ → ℝ) (homega : 0 < omega)
    (heps : ∀ j, 0 < epsL j) (hmu : ∀ j, 0 < muL j) (L : ℕ) (d : ℕ → ℝ)
    (hd : IsInterfaces L d) (l l' : ℕ) (krho : ℝ) (hkrho : 0 ≤ krho)
    (hkz : vkz (waveNum omega epsL muL l') krho ≠ 0)
    (psiD : Dir → Dir → ℝ → ℂ) (psiF : ℝ → ℝ → ℂ) (z z' : ℝ)
    (hz : InLayer L d l z) (hz' : InLayer L d l' z')
    (hF : l = l' → DifferentiableAt ℝ (fun w => psiF z w) z') :
    -deriv (fun w => (if l = l' then (1 : ℂ) else 0) * psiF z w
        + psiReac omega (waveNum omega epsL muL) muL d l l' psiD krho z w) z' =
      -(if l = l' then (1 : ℂ) else 0) * deriv (fun w => psiF z w) z'
        + Complex.I / (2 * (omega : ℂ) * (muL l' : ℂ)) *
          ∑ a : Dir, ∑ b : Dir, (sgnS l' l' b : ℂ) * psiD a b krho *
            Zfun (waveNum omega epsL muL) d l l' a b krho z z' := by
  set K := waveNum omega epsL muL
  set kz' := vkz (K l') krho
  have hR : HasDerivAt (fun w => psiReac omega K muL d l l' psiD krho z w)
      (-(2 * (omega : ℂ) * (muL l' : ℂ) * kz')⁻¹ *
        ∑ a : Dir, ∑ b : Dir, psiD a b krho *
          ((sgnS l' l' b : ℂ) * (Complex.I * kz') * Zfun K d l l' a b krho z z')) z' := by
    unfold psiReac
    apply HasDerivAt.const_mul
    simp only [Fintype.sum_bool]
    refine HasDerivAt.add (HasDerivAt.add ?_ ?_) (HasDerivAt.add ?_ ?_) <;>
      exact (hasDerivAt_Zfun_src K d l l' _ _ krho z z').const_mul _
  have hw : (omega : ℂ) ≠ 0 := by exact_mod_cast homega.ne'
  have hm : (muL l' : ℂ) ≠ 0 := by exact_mod_cast (hmu l').ne'
  have key : -((-(2 * (omega : ℂ) * (muL l' : ℂ) * kz')⁻¹ *
        ∑ a : Dir, ∑ b : Dir, psiD a b krho *
          ((sgnS l' l' b : ℂ) * (Complex.I * kz') * Zfun K d l l' a b krho z z'))) =
      Complex.I / (2 * (omega : ℂ) * (muL l' : ℂ)) *
          ∑ a : Dir, ∑ b : Dir, (sgnS l' l' b : ℂ) * psiD a b krho *
            Zfun K d l l' a b krho z z' := by
    simp only [Fintype.sum_bool]
    field_simp
  by_cases hl : l = l'
  · have hF' := (hF hl).hasDerivAt
    have hsum := (hF'.const_mul (1 : ℂ)).fun_add hR
    subst hl
    simp only [if_true] at hsum ⊢
    rw [hsum.deriv, ← key]
    ring
  · simp only [hl, if_false, zero_mul, zero_add, neg_zero]
    rw [hR.deriv, key]
