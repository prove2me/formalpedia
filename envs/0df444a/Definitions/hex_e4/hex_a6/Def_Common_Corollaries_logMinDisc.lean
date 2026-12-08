-- Prove2me | Definitions.hex_e4.hex_a6.Def_Common_Corollaries_logMinDisc
-- name    : Common_Corollaries_logMinDisc
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:48:35.067498+00:00
-- url     : https://prove2.me/theorems/e4a6912f-778c-59cc-9ab0-f6fa195c849e
-- title:
--   Log of minimal discriminant
-- statement:
--   A real number: the sum over places of minimal discriminant order times log of the norm, divided by the degree of the number field.
-- source:
--   alpo.ge/statements_only, SzpiroConjectureSharp.lean:65 (identical copy shared by SzpiroConjecture.lean, SzpiroConjectureSharp.lean)

import Mathlib
import Definitions.hex_cb.hex_6f.Def_Common_Corollaries_minDiscOrd

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace Common
namespace Corollaries
open IsDedekindDomain NumberField Real Module
section NumberField
variable {F : Type} [Field F] [NumberField F]

noncomputable def logMinDisc (W : WeierstrassCurve F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (minDiscOrd v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ F


