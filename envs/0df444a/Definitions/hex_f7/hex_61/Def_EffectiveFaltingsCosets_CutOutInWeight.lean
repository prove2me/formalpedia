-- Prove2me | Definitions.hex_f7.hex_61.Def_EffectiveFaltingsCosets_CutOutInWeight
-- name    : EffectiveFaltingsCosets_CutOutInWeight
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:57:27.476098+00:00
-- url     : https://prove2.me/theorems/f76117c9-3d81-5ea3-a9d1-fbaffe882323
-- title:
--   Cut out in weight statement
-- statement:
--   An off cut cosets statement with Ackermann bounds and the weight function $g\mapsto (g+2)^{2(g+2)^2}$.
-- source:
--   alpo.ge/statements_only, EffectiveFaltingsCosets.lean:424

import Mathlib
import Definitions.hex_ef.hex_db.Def_EffectiveFaltingsCosets_AbelianSetting_OffCutCosetsWith

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace EffectiveFaltingsCosets

def CutOutInWeight : Prop :=
  AbelianSetting.OffCutCosetsWith (fun g => ack 17 (g + 5)) (fun g d => ack 17 (g + d + 5))
    fun g => (g + 2) ^ (2 * (g + 2) ^ 2)


