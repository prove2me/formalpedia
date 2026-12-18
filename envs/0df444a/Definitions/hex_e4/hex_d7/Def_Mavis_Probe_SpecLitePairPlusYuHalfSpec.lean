-- Prove2me | Definitions.hex_e4.hex_d7.Def_Mavis_Probe_SpecLitePairPlusYuHalfSpec
-- name    : Mavis_Probe_SpecLitePairPlusYuHalfSpec
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T01:58:19.545479+00:00
-- url     : https://prove2.me/theorems/e4d7846a-0fd2-59aa-b319-9e7bb3ead662
-- title:
--   Probe: both trimmed YuQ9 spec cards together with the YuHalf spec card
-- statement:
--   Instrumentation card. The body opens the namespace YuQ9.Spec and declares a trivial proposition, so the card compiles if and only if the namespace resolves inside the given import closure; the import list is the whole experiment. Publishing shows that this import combination is harmless and isolates the failing combination among the probe set.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean

import Definitions.hex_ad.hex_2c.Def_YuQ9_SpecLite
import Definitions.hex_f2.hex_e9.Def_YuQ9_SpecSanityLite
import Definitions.hex_07.hex_3a.Def_YuHalf_Spec

open YuQ9.Spec

/-- Probe: the import list is the whole experiment; the body is trivial. -/
def probeSpecLitePairPlusYuHalfSpec : Prop := True


