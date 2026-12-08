-- Prove2me | Definitions.hex_f1.hex_47.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Pair_bad
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_Pair_bad
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:52:26.956469+00:00
-- url     : https://prove2.me/theorems/f1473b90-7d3d-552f-a801-7280e0298c9b
-- title:
--   Bad primes of a pair
-- statement:
--   The set of primes of a number field where the pointed curve pair does not have good reduction.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:616

import Mathlib
import Definitions.hex_b7.hex_78.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Pair_IsGoodAt

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic.SmoothCurve
open CategoryTheory AlgebraicGeometry Module NumberField Height IsDedekindDomain

def Pair.bad {F : Type} [Field F] [NumberField F] (P : Pair F) : Set (HeightOneSpectrum (𝓞 F)) :=
  {l | ¬ P.IsGoodAt (l.valuation F).valuationSubring}


