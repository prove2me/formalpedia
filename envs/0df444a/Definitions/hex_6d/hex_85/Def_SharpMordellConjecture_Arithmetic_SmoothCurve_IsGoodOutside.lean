-- Prove2me | Definitions.hex_6d.hex_85.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_IsGoodOutside
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_IsGoodOutside
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:45:33.954414+00:00
-- url     : https://prove2.me/theorems/6d85e489-2690-5b54-b469-a4364b6c33b1
-- title:
--   Curve has good reduction outside a finite set
-- statement:
--   A predicate saying a curve over a number field has good reduction at every prime of the ring of integers outside a finite set $S$.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:281

import Mathlib
import Definitions.hex_da.hex_dc.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_HasGoodReduction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic
open CategoryTheory AlgebraicGeometry Module
namespace SmoothCurve
variable {F : Type} [Field F] (C : SmoothCurve F)
open NumberField IsDedekindDomain

def IsGoodOutside {F : Type} [Field F] [NumberField F] (C : SmoothCurve F) (S : Finset (HeightOneSpectrum (𝓞 F))) :
    Prop := ∀ l ∉ S, C.HasGoodReduction (l.valuation F).valuationSubring


