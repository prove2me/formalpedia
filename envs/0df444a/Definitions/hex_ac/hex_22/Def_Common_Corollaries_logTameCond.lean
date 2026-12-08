-- Prove2me | Definitions.hex_ac.hex_22.Def_Common_Corollaries_logTameCond
-- name    : Common_Corollaries_logTameCond
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:51:35.48589+00:00
-- url     : https://prove2.me/theorems/ac226492-e0cf-5982-b70d-db76f53f5b71
-- title:
--   Log of tame conductor
-- statement:
--   A real number: the sum over places of the tame conductor exponent times log of the norm, divided by the degree of the number field.
-- source:
--   alpo.ge/statements_only, SzpiroConjectureSharp.lean:69 (identical copy shared by SzpiroConjecture.lean, SzpiroConjectureSharp.lean)

import Mathlib
import Definitions.hex_39.hex_9c.Def_Common_Corollaries_condExp

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace Common
namespace Corollaries
open IsDedekindDomain NumberField Real Module
section NumberField
variable {F : Type} [Field F] [NumberField F]

noncomputable def logTameCond (W : WeierstrassCurve F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (condExp v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ F


