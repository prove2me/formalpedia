-- Prove2me | Definitions.hex_7c.hex_62.Def_BombieriLangHeights_AbcStatement_Pair_IsLogForm
-- name    : BombieriLangHeights_AbcStatement_Pair_IsLogForm
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:46:18.010707+00:00
-- url     : https://prove2.me/theorems/7c62273b-babd-58d1-91f9-4362765b0314
-- title:
--   Logarithmic form of a pair
-- statement:
--   Holds when an element, scaled by a power of a coordinate, is locally a sum of regular coefficients times products of logarithmic Jacobians.
-- source:
--   alpo.ge/statements_only, BombieriLangHeights.lean:102

import Mathlib
import Definitions.hex_83.hex_e8.Def_BombieriLangHeights_AbcStatement_Pair_UnitOff
import Definitions.hex_e0.hex_d4.Def_BombieriLangHeights_AbcStatement_Pair_logJacobian

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangHeights
namespace AbcStatement
open NumberField Height IsDedekindDomain Real Module MvPolynomial
namespace Pair
variable (P : Pair)

def IsLogForm (m k : ℕ) (f : P.K) : Prop :=
  ∀ b q, ∃ (t : ℕ) (c : Fin t → P.K) (u : Fin t → Fin m → Fin P.n → P.K),
    (∀ a, P.RegularAt b q (c a)) ∧ (∀ a e i, P.UnitOff b q (u a e i)) ∧
      f / P.x b ^ k = ∑ a, c a * ∏ e, P.logJacobian (u a e)


