-- Prove2me | Definitions.hex_d3.hex_65.Def_FourTermEquation_Arithmetic_LevelSeven_NumberFieldForm_count_v2
-- name    : FourTermEquation_Arithmetic_LevelSeven_NumberFieldForm_count_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:21.718347+00:00
-- url     : https://prove2.me/theorems/d365e02e-a306-55ca-8254-2e822d849798
-- title:
--   Log-norm count of primes
-- statement:
--   The sum of the log norms of the primes of a number field that satisfy a given predicate.
-- source:
--   alpo.ge/statements_only, FourTermEquation.lean:14

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace FourTermEquation
namespace Arithmetic.LevelSeven.NumberFieldForm
open NumberField Height Module
open IsDedekindDomain

def count {F : Type} [Field F] [NumberField F] (P : HeightOneSpectrum (𝓞 F) → Prop) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : P v), Real.log (Ideal.absNorm v.asIdeal)


