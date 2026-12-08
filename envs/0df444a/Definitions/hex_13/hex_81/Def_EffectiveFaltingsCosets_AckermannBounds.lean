-- Prove2me | Definitions.hex_13.hex_81.Def_EffectiveFaltingsCosets_AckermannBounds
-- name    : EffectiveFaltingsCosets_AckermannBounds
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:02:31.929384+00:00
-- url     : https://prove2.me/theorems/1381633a-7140-5868-b6ed-f68000056a5f
-- title:
--   Ackermann bounds for cosets
-- statement:
--   The conjunction of an off-cosets statement and a coset list statement, with explicit Ackermann function bounds.
-- source:
--   alpo.ge/statements_only, EffectiveFaltingsCosets.lean:420

import Mathlib
import Definitions.hex_4b.hex_08.Def_EffectiveFaltingsCosets_AbelianSetting_OffCosetsWith
import Definitions.hex_6c.hex_ad.Def_EffectiveFaltingsCosets_Corollaries_LogCotangent_CosetListWith

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace EffectiveFaltingsCosets

def AckermannBounds : Prop :=
  (AbelianSetting.OffCosetsWith (fun g => ack 17 (g + 5)) fun g d => ack 17 (g + d + 5)) ∧
  Corollaries.LogCotangent.CosetListWith (fun g => ack 18 (g + 5)) fun g d => ack 18 (g + d + 5)


