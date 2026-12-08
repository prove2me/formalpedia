-- Prove2me | Definitions.hex_8f.hex_e2.Def_Common_AbcStatement_logarithmicRadical
-- name    : Common_AbcStatement_logarithmicRadical
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:36:26.142819+00:00
-- url     : https://prove2.me/theorems/8fe2fa49-51e0-526a-9722-5471bb66c764
-- title:
--   Logarithmic radical of a field element
-- statement:
--   Sum of log norms of the primes where $x$ or $x-1$ has a nontrivial valuation, divided by the field degree.
-- source:
--   alpo.ge/statements_only, AbcInequalityFields.lean:19 (identical copy shared by AbcInequalityFields.lean, AbcInequalityRelative.lean)

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace Common
section
namespace AbcStatement
open NumberField Height IsDedekindDomain Real Module
variable {F : Type} [Field F] [NumberField F]

noncomputable def logarithmicRadical (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F


