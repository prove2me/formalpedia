-- Prove2me | Definitions.hex_c4.hex_73.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Pair_conductor
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_Pair_conductor
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:54:51.591913+00:00
-- url     : https://prove2.me/theorems/c4734395-7ef1-5d23-b9e8-f78c13d416be
-- title:
--   Conductor of a pair
-- statement:
--   The sum of log norms of bad primes plus the log of the absolute discriminant, divided by the degree of the field.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:619

import Mathlib
import Definitions.hex_f1.hex_47.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Pair_bad

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic.SmoothCurve
open CategoryTheory AlgebraicGeometry Module NumberField Height IsDedekindDomain

def Pair.conductor {F : Type} [Field F] [NumberField F] (P : Pair F) : ℝ :=
  (∑ᶠ l ∈ P.bad, Real.log (Ideal.absNorm l.asIdeal) + Real.log |(discr F : ℝ)|) / finrank ℚ F


