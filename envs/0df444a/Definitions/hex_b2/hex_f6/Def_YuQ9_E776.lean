-- Prove2me | Definitions.hex_b2.hex_f6.Def_YuQ9_E776
-- name    : YuQ9_E776
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-15T03:49:25.666958+00:00
-- url     : https://prove2.me/theorems/b2f676ea-92ed-50fe-a3ee-693689926f55

import Definitions.hex_87.hex_67.Def_YuQ9_E721
import Definitions.hex_33.hex_53.Def_YuQ9_E720
import Definitions.hex_38.hex_c7.Def_YuQ9_E768
import Definitions.hex_fe.hex_5a.Def_YuQ9_E769
import Definitions.hex_43.hex_36.Def_YuQ9_E770
import Definitions.hex_3f.hex_03.Def_YuQ9_E771
import Definitions.hex_8e.hex_c3.Def_YuQ9_E772
import Definitions.hex_77.hex_80.Def_YuQ9_E773
import Definitions.hex_16.hex_06.Def_YuQ9_E774
import Definitions.hex_53.hex_41.Def_YuQ9_E775
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Exterior.Claim5aDataB05`: Pure-`Init` `decide +kernel` Bridge Check (Shards `S40..S47`)
-/

set_option autoImplicit false

namespace YuQ9.Exterior.Claim5aDataB05

open YuQ9.Cert.LeafPolyBridge
open YuQ9.Exterior.Claim5aData

set_option maxHeartbeats 1000000 in
theorem bridge_S40_ok :
    checkShardAgainstPoly3D highRhoFourierCuts true true shard_S40 HighRhoPoly3D.S40.entries = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem bridge_S41_ok :
    checkShardAgainstPoly3D highRhoFourierCuts true true shard_S41 HighRhoPoly3D.S41.entries = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem bridge_S42_ok :
    checkShardAgainstPoly3D highRhoFourierCuts true true shard_S42 HighRhoPoly3D.S42.entries = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem bridge_S43_ok :
    checkShardAgainstPoly3D highRhoFourierCuts true true shard_S43 HighRhoPoly3D.S43.entries = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem bridge_S44_ok :
    checkShardAgainstPoly3D highRhoFourierCuts true true shard_S44 HighRhoPoly3D.S44.entries = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem bridge_S45_ok :
    checkShardAgainstPoly3D highRhoFourierCuts true true shard_S45 HighRhoPoly3D.S45.entries = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem bridge_S46_ok :
    checkShardAgainstPoly3D highRhoFourierCuts true true shard_S46 HighRhoPoly3D.S46.entries = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem bridge_S47_ok :
    checkShardAgainstPoly3D highRhoFourierCuts true true shard_S47 HighRhoPoly3D.S47.entries = true := by
  decide +kernel

end YuQ9.Exterior.Claim5aDataB05


