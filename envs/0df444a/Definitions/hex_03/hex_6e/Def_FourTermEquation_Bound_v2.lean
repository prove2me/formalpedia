-- Prove2me | Definitions.hex_03.hex_6e.Def_FourTermEquation_Bound_v2
-- name    : FourTermEquation_Bound_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:44:58.187308+00:00
-- url     : https://prove2.me/theorems/036e120e-6a70-5b98-9f7e-a83e19f9b2c9
-- title:
--   Four-term equation bound
-- statement:
--   The off-lines height bound for four-term equations.
-- source:
--   alpo.ge/statements_only, FourTermEquation.lean:31

import Mathlib
import Definitions.hex_3d.hex_b8.Def_FourTermEquation_Arithmetic_PlaneOctic_OffLines_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace FourTermEquation

def Bound : Prop :=
  Arithmetic.PlaneOctic.OffLines


