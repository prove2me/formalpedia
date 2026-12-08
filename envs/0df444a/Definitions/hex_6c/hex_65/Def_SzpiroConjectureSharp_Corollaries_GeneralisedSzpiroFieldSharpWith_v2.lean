-- Prove2me | Definitions.hex_6c.hex_65.Def_SzpiroConjectureSharp_Corollaries_GeneralisedSzpiroFieldSharpWith_v2
-- name    : SzpiroConjectureSharp_Corollaries_GeneralisedSzpiroFieldSharpWith_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:56:40.572329+00:00
-- url     : https://prove2.me/theorems/6c65e6c3-2c42-5494-aa52-d50e917479ec
-- title:
--   Generalised Szpiro inequality over number fields
-- statement:
--   A predicate on a constant function $C$: the naive curve height is bounded by $(6+1/(m+1))$ times a tame conductor and discriminant term, plus $C(d,m)$.
-- source:
--   alpo.ge/statements_only, SzpiroConjectureSharp.lean:124

import Mathlib
import Definitions.hex_e6.hex_17.Def_Common_Corollaries_SzpiroFieldSharpWith
import Definitions.hex_0d.hex_0b.Def_SzpiroConjectureSharp_Corollaries_naiveCurveHeight_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SzpiroConjectureSharp
namespace Corollaries
open IsDedekindDomain NumberField Real Module

def GeneralisedSzpiroFieldSharpWith (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      naiveCurveHeight W ≤
        (6 + 1 / ((m : ℝ) + 1)) * (Common.Corollaries.logTameCond W + log |(discr F : ℝ)| / d) + C d m


