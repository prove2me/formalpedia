-- Prove2me | Definitions.hex_88.hex_56.Def_SzpiroConjectureSharp_Corollaries_JInvariantHeightFieldSharpWith
-- name    : SzpiroConjectureSharp_Corollaries_JInvariantHeightFieldSharpWith
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:56:35.862794+00:00
-- url     : https://prove2.me/theorems/8856a1f5-ab2c-5f02-8235-88956fc828bb
-- title:
--   J-invariant height inequality over number fields
-- statement:
--   A predicate on a constant function $C$: the absolute log height of the invariant is bounded by $(6+1/(m+1))$ times a tame conductor and discriminant term, plus $C(d,m)$.
-- source:
--   alpo.ge/statements_only, SzpiroConjectureSharp.lean:118

import Mathlib
import Definitions.hex_d6.hex_22.Def_Common_AbcStatement_absoluteLogHeight
import Definitions.hex_e6.hex_17.Def_Common_Corollaries_SzpiroFieldSharpWith
import Definitions.hex_8b.hex_d9.Def_SzpiroConjectureSharp_Corollaries_jInv_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SzpiroConjectureSharp
namespace Corollaries
open IsDedekindDomain NumberField Real Module

def JInvariantHeightFieldSharpWith (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      Common.AbcStatement.absoluteLogHeight (jInv W) ≤
        (6 + 1 / ((m : ℝ) + 1)) * (Common.Corollaries.logTameCond W + log |(discr F : ℝ)| / d) + C d m


