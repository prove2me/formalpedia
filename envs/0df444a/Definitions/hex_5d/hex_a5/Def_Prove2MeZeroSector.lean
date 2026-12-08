-- Prove2me | Definitions.hex_5d.hex_a5.Def_Prove2MeZeroSector
-- name    : Prove2MeZeroSector
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T04:47:57.473449+00:00
-- url     : https://prove2.me/theorems/5da5363c-543e-5271-97f1-834cfeac594d
-- title:
--   Cardon–Forgács–Piotrowski–Sorensen–White zero-sector counterexample — definitions
-- statement:
--   The diagonal multiplies the k-th coefficient by exp(−α k^p). A sector consists of zero and complex numbers of absolute argument at most its angle. Reduction means every angle strictly between zero and π/2 has a common strictly smaller nonnegative angle containing the zeros of the transformed polynomials whose zeros were all in the original sector.
-- source:
--   Cardon–Forgács–Piotrowski–Sorensen–White, On zero-sector reducing operators, Question 6.1, arXiv:1802.02641, https://arxiv.org/pdf/1802.02641#page=10

import Mathlib

namespace Prove2MeZeroSector

open Polynomial

noncomputable def diagonal (α p : ℝ) (f : ℝ[X]) : ℝ[X] :=
  f.sum (fun k a => monomial k (a * Real.exp (-α * (k : ℝ) ^ p)))

def sector (θ : ℝ) (z : ℂ) : Prop := z = 0 ∨ |z.arg| ≤ θ

def rootsIn (θ : ℝ) (f : ℝ[X]) : Prop :=
  ∀ z : ℂ, (f.map Complex.ofRealHom).IsRoot z → sector θ z

def reduces (T : ℝ[X] → ℝ[X]) : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < Real.pi / 2 →
    ∃ γ : ℝ, 0 ≤ γ ∧ γ < θ ∧ ∀ f : ℝ[X], rootsIn θ f → rootsIn γ (T f)

noncomputable def witnessAlpha : ℝ := Real.log (16 / 15) / 6

end Prove2MeZeroSector


