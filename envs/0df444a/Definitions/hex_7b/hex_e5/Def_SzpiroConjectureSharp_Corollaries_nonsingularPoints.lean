-- Prove2me | Definitions.hex_7b.hex_e5.Def_SzpiroConjectureSharp_Corollaries_nonsingularPoints
-- name    : SzpiroConjectureSharp_Corollaries_nonsingularPoints
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:00.574367+00:00
-- url     : https://prove2.me/theorems/7be5701f-dba8-56f7-b643-ce25755b7cc6
-- title:
--   Nonsingular points of a local curve
-- statement:
--   The set of $\mathbb{Q}_p$-points of a Weierstrass curve over $\mathbb{Z}_p$ that are not singular modulo $p$, by norm conditions on the coordinates and partial derivatives.
-- source:
--   alpo.ge/statements_only, SzpiroConjectureSharp.lean:221

import Mathlib
import Definitions.hex_ff.hex_9c.Def_SzpiroConjectureSharp_Corollaries_twoCubic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SzpiroConjectureSharp
namespace Corollaries
open Real WeierstrassCurve CongruenceSubgroup
open scoped Classical

def nonsingularPoints {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) :
    Set (W.baseChange ℚ_[p]).toAffine.Point :=
  {P | ∀ x y h, P = .some x y h → ¬ (‖x‖ ≤ 1 ∧ ‖2 * y + W.a₁ * x + W.a₃‖ < 1 ∧
    ‖W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)‖ < 1)}


