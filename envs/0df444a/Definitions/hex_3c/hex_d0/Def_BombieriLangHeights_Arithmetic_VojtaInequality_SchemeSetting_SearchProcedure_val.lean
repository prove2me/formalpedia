-- Prove2me | Definitions.hex_3c.hex_d0.Def_BombieriLangHeights_Arithmetic_VojtaInequality_SchemeSetting_SearchProcedure_val
-- name    : BombieriLangHeights_Arithmetic_VojtaInequality_SchemeSetting_SearchProcedure_val
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:38:38.906941+00:00
-- url     : https://prove2.me/theorems/3cd05256-1602-5061-bbba-7aa506ef36a4
-- title:
--   Value of a search procedure
-- statement:
--   Evaluates a search procedure at an assignment $x$: the sum of the signed products of the chosen variables.
-- source:
--   alpo.ge/statements_only, BombieriLangHeights.lean:388

import Mathlib
import Definitions.hex_7d.hex_c4.Def_BombieriLangHeights_Arithmetic_VojtaInequality_SchemeSetting_SearchProcedure

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangHeights
namespace Arithmetic.VojtaInequality.SchemeSetting
namespace SearchProcedure

def val {R : Type} [CommRing R] (x : ℕ → R) (p : SearchProcedure) : R :=
  (p.map fun m => (if m.1 then -1 else 1) * (m.2.map x).prod).sum


