-- Prove2me | Definitions.hex_6d.hex_53.Def_Common_Corollaries_LogCotangent_coeffHeight
-- name    : Common_Corollaries_LogCotangent_coeffHeight
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:03.44597+00:00
-- url     : https://prove2.me/theorems/6d536332-e9cf-5ad4-935b-76c6acbaf973
-- title:
--   Coefficient height of a polynomial
-- statement:
--   The sum of the logarithmic heights of the coefficients of a multivariate polynomial over a number field.
-- source:
--   alpo.ge/statements_only, EffectiveFaltingsCosets.lean:270 (identical copy shared by EffectiveFaltings.lean, EffectiveFaltingsCosets.lean)

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace Common
noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial

def coeffHeight {F τ : Type} [Field F] [NumberField F] (p : MvPolynomial τ F) : ℝ :=
  ∑ α ∈ p.support, logHeight₁ (p.coeff α)


