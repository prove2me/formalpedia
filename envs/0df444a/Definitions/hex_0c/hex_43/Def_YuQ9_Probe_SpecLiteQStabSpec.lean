-- Prove2me | Definitions.hex_0c.hex_43.Def_YuQ9_Probe_SpecLiteQStabSpec
-- name    : YuQ9_Probe_SpecLiteQStabSpec
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T01:48:09.900335+00:00
-- url     : https://prove2.me/theorems/0c43d1c6-e586-5ba0-8c94-ecb103e597de
-- title:
--   Probe: trimmed YuQ9 spec + Def_QStab_Spec
-- statement:
--   Tests whether the 13 KB trimmed Definitions.Def_YuQ9_SpecLite coexists with Definitions.Def_QStab_Spec (the card that carries the whole of Mathlib through upstream QStab/Spec.lean). The same pairing with the 118 KB Def_YuQ9_E798 already FAILED at open YuQ9.Spec, so this isolates the effect of the trim.

import Definitions.hex_ad.hex_2c.Def_YuQ9_SpecLite
import Definitions.hex_98.hex_c9.Def_QStab_Spec

namespace YuQ9.Bridge

open YuQ9.Spec

theorem solution : True := trivial

end YuQ9.Bridge


