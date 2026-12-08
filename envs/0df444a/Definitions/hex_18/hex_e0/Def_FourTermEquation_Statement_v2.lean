-- Prove2me | Definitions.hex_18.hex_e0.Def_FourTermEquation_Statement_v2
-- name    : FourTermEquation_Statement_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:47:11.062931+00:00
-- url     : https://prove2.me/theorems/18e06424-53e6-51ca-ae32-ca7a45dfb573
-- title:
--   Four-term equation, statement
-- statement:
--   The statement that the four-term equation height bound holds.
-- source:
--   alpo.ge/statements_only, FourTermEquation.lean:34

import Mathlib
import Definitions.hex_03.hex_6e.Def_FourTermEquation_Bound_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace FourTermEquation

def Statement : Prop :=
  Bound


