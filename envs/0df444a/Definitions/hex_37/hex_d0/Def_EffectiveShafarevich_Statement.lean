-- Prove2me | Definitions.hex_37.hex_d0.Def_EffectiveShafarevich_Statement
-- name    : EffectiveShafarevich_Statement
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:56:59.64391+00:00
-- url     : https://prove2.me/theorems/37d08412-d116-5277-83da-4d2f13e09845
-- title:
--   Effective Shafarevich statement
-- statement:
--   The small-model statement with the bound function given by the Ackermann function at 28.
-- source:
--   alpo.ge/statements_only, EffectiveShafarevich.lean:99

import Mathlib
import Definitions.hex_b0.hex_32.Def_EffectiveShafarevich_Arithmetic_SmoothCurve_SmallModel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace EffectiveShafarevich

def Statement : Prop :=
  Arithmetic.SmoothCurve.SmallModel (fun b => ack 28 (b + 5))


