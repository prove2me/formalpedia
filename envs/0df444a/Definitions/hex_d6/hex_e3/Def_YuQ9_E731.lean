-- Prove2me | Definitions.hex_d6.hex_e3.Def_YuQ9_E731
-- name    : YuQ9_E731
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-15T02:22:23.365362+00:00
-- url     : https://prove2.me/theorems/d6e3bd10-3381-539e-89ca-ed49eff0f332

import Definitions.hex_87.hex_67.Def_YuQ9_E721
import Definitions.hex_7f.hex_14.Def_YuQ9_E719
import Definitions.hex_d3.hex_59.Def_YuQ9_E723
import Definitions.hex_d6.hex_3c.Def_YuQ9_E724
import Definitions.hex_0b.hex_69.Def_YuQ9_E725
import Definitions.hex_b6.hex_77.Def_YuQ9_E726
import Definitions.hex_fa.hex_61.Def_YuQ9_E727
import Definitions.hex_49.hex_6b.Def_YuQ9_E728
import Definitions.hex_06.hex_43.Def_YuQ9_E729
import Definitions.hex_63.hex_22.Def_YuQ9_E730
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Exterior.Claim5aDataB00`: Pure-`Init` `decide +kernel` Bridge Check (Shards `S00..S07`)
-/

set_option autoImplicit false

namespace YuQ9.Exterior.Claim5aDataB00

open YuQ9.Cert.LeafPolyBridge
open YuQ9.Exterior.Claim5aData

set_option maxHeartbeats 1000000 in
theorem bridge_S00_ok :
    checkShardAgainstPoly3D highRhoFourierCuts true true shard_S00 HighRhoPoly3D.S00.entries = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem bridge_S01_ok :
    checkShardAgainstPoly3D highRhoFourierCuts true true shard_S01 HighRhoPoly3D.S01.entries = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem bridge_S02_ok :
    checkShardAgainstPoly3D highRhoFourierCuts true true shard_S02 HighRhoPoly3D.S02.entries = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem bridge_S03_ok :
    checkShardAgainstPoly3D highRhoFourierCuts true true shard_S03 HighRhoPoly3D.S03.entries = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem bridge_S04_ok :
    checkShardAgainstPoly3D highRhoFourierCuts true true shard_S04 HighRhoPoly3D.S04.entries = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem bridge_S05_ok :
    checkShardAgainstPoly3D highRhoFourierCuts true true shard_S05 HighRhoPoly3D.S05.entries = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem bridge_S06_ok :
    checkShardAgainstPoly3D highRhoFourierCuts true true shard_S06 HighRhoPoly3D.S06.entries = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem bridge_S07_ok :
    checkShardAgainstPoly3D highRhoFourierCuts true true shard_S07 HighRhoPoly3D.S07.entries = true := by
  decide +kernel

end YuQ9.Exterior.Claim5aDataB00


