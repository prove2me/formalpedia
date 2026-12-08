-- Prove2me | Definitions.hex_ba.hex_ec.Def_BombieriLangHeights_FromEquations
-- name    : BombieriLangHeights_FromEquations
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:56:03.419885+00:00
-- url     : https://prove2.me/theorems/baec77ca-c925-558a-a0fd-7e04ca2e4ffb
-- title:
--   Bombieri-Lang heights, equations part
-- statement:
--   The conjunction of the projective-height statements (level, general, special, hyperbolic) and the logarithmic-height statements (general, special, hyperbolic).
-- source:
--   alpo.ge/statements_only, BombieriLangHeights.lean:418

import Mathlib
import Definitions.hex_e1.hex_37.Def_BombieriLangHeights_Arithmetic_LogarithmicHeights_General
import Definitions.hex_7c.hex_ff.Def_BombieriLangHeights_Arithmetic_LogarithmicHeights_Hyperbolic
import Definitions.hex_a1.hex_ec.Def_BombieriLangHeights_Arithmetic_LogarithmicHeights_Special
import Definitions.hex_92.hex_94.Def_BombieriLangHeights_Arithmetic_ProjectiveHeights_General
import Definitions.hex_ab.hex_d9.Def_BombieriLangHeights_Arithmetic_ProjectiveHeights_Hyperbolic
import Definitions.hex_90.hex_9c.Def_BombieriLangHeights_Arithmetic_ProjectiveHeights_Level
import Definitions.hex_f6.hex_e3.Def_BombieriLangHeights_Arithmetic_ProjectiveHeights_Special

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangHeights

def FromEquations : Prop :=
  Arithmetic.ProjectiveHeights.Level ∧ Arithmetic.ProjectiveHeights.General ∧ Arithmetic.ProjectiveHeights.Special ∧ Arithmetic.ProjectiveHeights.Hyperbolic ∧
    Arithmetic.LogarithmicHeights.General ∧ Arithmetic.LogarithmicHeights.Special ∧ Arithmetic.LogarithmicHeights.Hyperbolic


