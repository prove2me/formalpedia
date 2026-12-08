-- Prove2me | Definitions.hex_e6.hex_17.Def_Common_Corollaries_SzpiroFieldSharpWith
-- name    : Common_Corollaries_SzpiroFieldSharpWith
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:53:53.135801+00:00
-- url     : https://prove2.me/theorems/e6174ba0-8877-51e0-9337-65c2f66e5917
-- title:
--   Sharp Szpiro inequality over number fields with constant
-- statement:
--   A predicate on a constant function $C$: for Weierstrass curves over number fields, the log minimal discriminant is at most $(6+1/(m+1))$ times a tame conductor and discriminant term, plus $C(d,m)$.
-- source:
--   alpo.ge/statements_only, SzpiroConjectureSharp.lean:112 (identical copy shared by SzpiroConjecture.lean, SzpiroConjectureSharp.lean)

import Mathlib
import Definitions.hex_e4.hex_a6.Def_Common_Corollaries_logMinDisc
import Definitions.hex_ac.hex_22.Def_Common_Corollaries_logTameCond

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace Common
namespace Corollaries
open IsDedekindDomain NumberField Real Module

def SzpiroFieldSharpWith (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      logMinDisc W ≤
        (6 + 1 / ((m : ℝ) + 1)) * (logTameCond W + log |(discr F : ℝ)| / d) + C d m


