-- Prove2me | Definitions.hex_51.hex_60.Def_EffectiveShafarevich_Arithmetic_SmoothCurve_IsGoodOutside_v2
-- name    : EffectiveShafarevich_Arithmetic_SmoothCurve_IsGoodOutside_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:45:40.44646+00:00
-- url     : https://prove2.me/theorems/5160bf4c-c650-587d-8cf9-05ffc4e2927f
-- title:
--   Curve has good reduction outside a finite set
-- statement:
--   A predicate saying a curve over a number field has good reduction at every prime of the ring of integers outside a finite set $S$.
-- source:
--   alpo.ge/statements_only, EffectiveShafarevich.lean:80

import Mathlib
import Definitions.hex_3b.hex_0a.Def_EffectiveShafarevich_Arithmetic_SmoothCurve_HasGoodReduction_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace EffectiveShafarevich
noncomputable section
namespace Arithmetic
open CategoryTheory AlgebraicGeometry Module
namespace SmoothCurve
variable {F : Type} [Field F] (C : SmoothCurve F)
open NumberField IsDedekindDomain

def IsGoodOutside {F : Type} [Field F] [NumberField F] (C : SmoothCurve F) (S : Finset (HeightOneSpectrum (𝓞 F))) :
    Prop := ∀ l ∉ S, C.HasGoodReduction (l.valuation F).valuationSubring


