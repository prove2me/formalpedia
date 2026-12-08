-- Prove2me | Definitions.hex_85.hex_75.Def_BombieriLangHeights_ExplicitlyComputed
-- name    : BombieriLangHeights_ExplicitlyComputed
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:46:44.68146+00:00
-- url     : https://prove2.me/theorems/8575f9c8-23df-5faf-bd10-c90f9af87944
-- title:
--   Hyperbolic algorithm is explicit
-- statement:
--   States that the hyperbolic search algorithm statement holds.
-- source:
--   alpo.ge/statements_only, BombieriLangHeights.lean:422

import Mathlib
import Definitions.hex_69.hex_70.Def_BombieriLangHeights_Arithmetic_SearchHeights_HyperbolicAlgorithm

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangHeights

def ExplicitlyComputed : Prop := Arithmetic.SearchHeights.HyperbolicAlgorithm


