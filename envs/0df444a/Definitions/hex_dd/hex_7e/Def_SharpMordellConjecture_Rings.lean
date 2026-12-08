-- Prove2me | Definitions.hex_dd.hex_7e.Def_SharpMordellConjecture_Rings
-- name    : SharpMordellConjecture_Rings
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:56:10.398902+00:00
-- url     : https://prove2.me/theorems/dd7e2c3a-2302-5ba0-bea9-df2073b79bf1
-- title:
--   Ring statements
-- statement:
--   A conjunction of the diagonal point-height and pair-height bounds for the nested bound.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:779

import Mathlib
import Definitions.hex_af.hex_e4.Def_SharpMordellConjecture_Arithmetic_MilnorWood_PairHeightDiagonal
import Definitions.hex_d3.hex_d5.Def_SharpMordellConjecture_Arithmetic_MilnorWood_PointHeightDiagonal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture

def Rings : Prop :=
  Arithmetic.MilnorWood.PointHeightDiagonal ∧ Arithmetic.MilnorWood.PairHeightDiagonal


