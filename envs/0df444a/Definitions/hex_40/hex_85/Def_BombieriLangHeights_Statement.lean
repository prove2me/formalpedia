-- Prove2me | Definitions.hex_40.hex_85.Def_BombieriLangHeights_Statement
-- name    : BombieriLangHeights_Statement
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:57:44.789191+00:00
-- url     : https://prove2.me/theorems/4085116a-27db-51eb-9c82-528861f91dc6
-- title:
--   Bombieri-Lang heights statement
-- statement:
--   The combined claim: the forms part, the equations part, and the explicit computability of the hyperbolic algorithm all hold.
-- source:
--   alpo.ge/statements_only, BombieriLangHeights.lean:424

import Mathlib
import Definitions.hex_85.hex_75.Def_BombieriLangHeights_ExplicitlyComputed
import Definitions.hex_ba.hex_ec.Def_BombieriLangHeights_FromEquations
import Definitions.hex_04.hex_3e.Def_BombieriLangHeights_WithForms

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangHeights

def Statement : Prop := WithForms ∧ FromEquations ∧ ExplicitlyComputed


