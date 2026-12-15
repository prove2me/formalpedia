-- Prove2me | Definitions.hex_8b.hex_ab.Def_YuQ9_E758
-- name    : YuQ9_E758
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-15T03:16:35.706615+00:00
-- url     : https://prove2.me/theorems/8bab6fb3-4272-5669-bee9-9704a490bc13

import Definitions.hex_87.hex_67.Def_YuQ9_E721
import Definitions.hex_33.hex_53.Def_YuQ9_E720
import Definitions.hex_96.hex_02.Def_YuQ9_E750
import Definitions.hex_1a.hex_fe.Def_YuQ9_E751
import Definitions.hex_ce.hex_79.Def_YuQ9_E752
import Definitions.hex_d0.hex_a5.Def_YuQ9_E753
import Definitions.hex_4b.hex_63.Def_YuQ9_E754
import Definitions.hex_1a.hex_10.Def_YuQ9_E755
import Definitions.hex_9c.hex_e8.Def_YuQ9_E756
import Definitions.hex_23.hex_e6.Def_YuQ9_E757
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Exterior.Claim5aDataB03`: Pure-`Init` `decide +kernel` Bridge Check (Shards `S24..S31`)
-/

set_option autoImplicit false

namespace YuQ9.Exterior.Claim5aDataB03

open YuQ9.Cert.LeafPolyBridge
open YuQ9.Exterior.Claim5aData

set_option maxHeartbeats 1000000 in
theorem bridge_S24_ok :
    checkShardAgainstPoly3D highRhoFourierCuts true true shard_S24 HighRhoPoly3D.S24.entries = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem bridge_S25_ok :
    checkShardAgainstPoly3D highRhoFourierCuts true true shard_S25 HighRhoPoly3D.S25.entries = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem bridge_S26_ok :
    checkShardAgainstPoly3D highRhoFourierCuts true true shard_S26 HighRhoPoly3D.S26.entries = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem bridge_S27_ok :
    checkShardAgainstPoly3D highRhoFourierCuts true true shard_S27 HighRhoPoly3D.S27.entries = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem bridge_S28_ok :
    checkShardAgainstPoly3D highRhoFourierCuts true true shard_S28 HighRhoPoly3D.S28.entries = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem bridge_S29_ok :
    checkShardAgainstPoly3D highRhoFourierCuts true true shard_S29 HighRhoPoly3D.S29.entries = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem bridge_S30_ok :
    checkShardAgainstPoly3D highRhoFourierCuts true true shard_S30 HighRhoPoly3D.S30.entries = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem bridge_S31_ok :
    checkShardAgainstPoly3D highRhoFourierCuts true true shard_S31 HighRhoPoly3D.S31.entries = true := by
  decide +kernel

end YuQ9.Exterior.Claim5aDataB03


