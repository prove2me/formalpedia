-- Prove2me | Definitions.hex_88.hex_0d.Def_YuQ9_Probe_E805aOpen
-- name    : YuQ9_Probe_E805aOpen
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T00:59:11.537809+00:00
-- url     : https://prove2.me/theorems/880dea82-c4a5-5106-9554-7e2b39455836
-- title:
--   Probe: does importing Definitions.Def_YuQ9_E805a break `open YuQ9.Spec` in the importer?
-- statement:
--   notation/namespace interaction probe

import Definitions.hex_29.hex_d5.Def_YuQ9_E805a

namespace YuQ9.Bridge

open YuQ9.Spec
open YuQ9.SpecSanity

theorem solution : True := trivial

end YuQ9.Bridge


