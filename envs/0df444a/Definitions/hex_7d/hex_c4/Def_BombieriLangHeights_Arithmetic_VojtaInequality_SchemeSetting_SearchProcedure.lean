-- Prove2me | Definitions.hex_7d.hex_c4.Def_BombieriLangHeights_Arithmetic_VojtaInequality_SchemeSetting_SearchProcedure
-- name    : BombieriLangHeights_Arithmetic_VojtaInequality_SchemeSetting_SearchProcedure
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:36:47.452078+00:00
-- url     : https://prove2.me/theorems/7dc497af-cf01-5d5d-8e3a-54e829e7990c
-- title:
--   Search procedure type
-- statement:
--   A search procedure is a list of signed monomials, each a sign flag together with a list of variable indices.
-- source:
--   alpo.ge/statements_only, BombieriLangHeights.lean:384

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangHeights
namespace Arithmetic.VojtaInequality.SchemeSetting

abbrev SearchProcedure : Type := List (Bool × List ℕ)


