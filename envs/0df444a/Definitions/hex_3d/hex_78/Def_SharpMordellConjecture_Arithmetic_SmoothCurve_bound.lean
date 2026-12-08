-- Prove2me | Definitions.hex_3d.hex_78.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_bound
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_bound
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:15.217485+00:00
-- url     : https://prove2.me/theorems/3d7884c8-1dd1-583f-8390-2a99605a1a42
-- title:
--   Height bound expression
-- statement:
--   The real number $a \sum_{l \in S} \log N(l) + b \log |\mathrm{disc}| + B$ built from a finite set of primes and constants.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:372

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic.SmoothCurve
open Module NumberField IsDedekindDomain Polynomial
open scoped LaurentSeries
section
variable {F : Type} [Field F] [NumberField F]

def bound (S : Finset (HeightOneSpectrum (𝓞 F))) (a b B : ℝ) : ℝ :=
  a * ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) + b * Real.log |(discr F : ℝ)| + B


