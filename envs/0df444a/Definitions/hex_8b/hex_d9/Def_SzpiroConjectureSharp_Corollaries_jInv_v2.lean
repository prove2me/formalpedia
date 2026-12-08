-- Prove2me | Definitions.hex_8b.hex_d9.Def_SzpiroConjectureSharp_Corollaries_jInv_v2
-- name    : SzpiroConjectureSharp_Corollaries_jInv_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:24.641484+00:00
-- url     : https://prove2.me/theorems/8bd998db-8a7a-54fc-b1eb-ca8fcb618e5c
-- title:
--   J-invariant inverse form
-- statement:
--   For a Weierstrass curve over a number field, the quantity $c_4^3/\Delta$.
-- source:
--   alpo.ge/statements_only, SzpiroConjectureSharp.lean:73

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SzpiroConjectureSharp
namespace Corollaries
open IsDedekindDomain NumberField Real Module
section NumberField
variable {F : Type} [Field F] [NumberField F]

def jInv (W : WeierstrassCurve F) : F := W.c₄ ^ 3 / W.Δ


