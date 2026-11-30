-- Prove2me | solution 1 for LiCriterion.iteratedDeriv_conj_eq_of_conj_invariant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:54:42.781828+00:00
-- url     : https://prove2.me/submissions/f422adb6-b387-4ca5-b0a9-567d6098abb8

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Definitions.hex_a4.hex_43.Def_Lc_LiCriterion_Pringsheim
import Theorems.hex_87.hex_04.Thm_LiCriterion_deriv_conj_eq_of_conj_invariant

set_option autoImplicit false
open Complex
open scoped ComplexConjugate
open LiCriterion
namespace LiCriterion
theorem _root_.solution (f : ℂ → ℂ) (hf : ∀ z, f (conj z) = conj (f z)) :
    ∀ n : ℕ, ∀ z : ℂ, (deriv^[n] f) (conj z) = conj ((deriv^[n] f) z) := by
  intro n
  induction n with
  | zero =>
      intro z
      simpa using hf z
  | succ n ih =>
      intro z
      simp only [Function.iterate_succ', Function.comp_apply]
      -- Apply the `deriv` lemma to `deriv^[n] f`, using the induction hypothesis as the
      -- conjugation commutation.
      have hcomm :
          ∀ w : ℂ, (deriv^[n] f) (conj w) = conj ((deriv^[n] f) w) := ih
      simpa using
        (deriv_conj_eq_of_conj_invariant (f := deriv^[n] f) hcomm z)
end LiCriterion
