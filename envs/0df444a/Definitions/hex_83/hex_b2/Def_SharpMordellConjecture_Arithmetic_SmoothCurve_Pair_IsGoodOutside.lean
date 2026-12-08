-- Prove2me | Definitions.hex_83.hex_b2.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Pair_IsGoodOutside
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_Pair_IsGoodOutside
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:52:29.650563+00:00
-- url     : https://prove2.me/theorems/83b29465-c0e8-54bc-909e-f6ae8adf51af
-- title:
--   Good reduction outside a set of primes
-- statement:
--   A predicate that a pointed curve pair has good reduction at every prime outside a finite set $S$.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:369

import Mathlib
import Definitions.hex_b7.hex_78.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Pair_IsGoodAt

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

def Pair.IsGoodOutside (P : Pair F) (S : Finset (HeightOneSpectrum (𝓞 F))) : Prop :=
  ∀ l ∉ S, P.IsGoodAt (l.valuation F).valuationSubring


