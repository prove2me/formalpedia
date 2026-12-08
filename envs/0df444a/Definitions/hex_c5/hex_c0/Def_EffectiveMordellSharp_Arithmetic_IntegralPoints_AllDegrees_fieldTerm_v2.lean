-- Prove2me | Definitions.hex_c5.hex_c0.Def_EffectiveMordellSharp_Arithmetic_IntegralPoints_AllDegrees_fieldTerm_v2
-- name    : EffectiveMordellSharp_Arithmetic_IntegralPoints_AllDegrees_fieldTerm_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:13.085479+00:00
-- url     : https://prove2.me/theorems/c5c0b7f6-ed7d-5c12-a159-ebb0a35e160f
-- title:
--   Field term in height bounds
-- statement:
--   A real number built from the log discriminant, the degree of a number field, and a tower-style power of the log of the degree.
-- source:
--   alpo.ge/statements_only, EffectiveMordellSharp.lean:100

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace EffectiveMordellSharp
namespace Arithmetic.IntegralPoints.AllDegrees
open NumberField MvPolynomial Module IsDedekindDomain

def fieldTerm (K : Type) [Field K] [NumberField K] : ℝ :=
  Real.log |(discr K : ℝ)| / finrank ℚ K + (1 + Real.log (finrank ℚ K)) ^ 2 ^ 55


