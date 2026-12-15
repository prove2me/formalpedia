-- Prove2me | Definitions.hex_d9.hex_5e.Def_YuQ9_E749
-- name    : YuQ9_E749
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-15T02:56:33.280858+00:00
-- url     : https://prove2.me/theorems/d95e51c0-bb09-503e-8551-5b18ef890132

import Definitions.hex_87.hex_67.Def_YuQ9_E721
import Definitions.hex_7f.hex_14.Def_YuQ9_E719
import Definitions.hex_9b.hex_40.Def_YuQ9_E741
import Definitions.hex_2b.hex_d5.Def_YuQ9_E742
import Definitions.hex_a6.hex_8f.Def_YuQ9_E743
import Definitions.hex_c3.hex_7f.Def_YuQ9_E744
import Definitions.hex_1b.hex_b6.Def_YuQ9_E745
import Definitions.hex_cf.hex_2d.Def_YuQ9_E746
import Definitions.hex_9b.hex_85.Def_YuQ9_E747
import Definitions.hex_e8.hex_67.Def_YuQ9_E748
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Exterior.Claim5aDataB02`: Pure-`Init` `decide +kernel` Bridge Check (Shards `S16..S23`)
-/

set_option autoImplicit false

namespace YuQ9.Exterior.Claim5aDataB02

open YuQ9.Cert.LeafPolyBridge
open YuQ9.Exterior.Claim5aData

set_option maxHeartbeats 1000000 in
theorem bridge_S16_ok :
    checkShardAgainstPoly3D highRhoFourierCuts true true shard_S16 HighRhoPoly3D.S16.entries = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem bridge_S17_ok :
    checkShardAgainstPoly3D highRhoFourierCuts true true shard_S17 HighRhoPoly3D.S17.entries = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem bridge_S18_ok :
    checkShardAgainstPoly3D highRhoFourierCuts true true shard_S18 HighRhoPoly3D.S18.entries = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem bridge_S19_ok :
    checkShardAgainstPoly3D highRhoFourierCuts true true shard_S19 HighRhoPoly3D.S19.entries = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem bridge_S20_ok :
    checkShardAgainstPoly3D highRhoFourierCuts true true shard_S20 HighRhoPoly3D.S20.entries = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem bridge_S21_ok :
    checkShardAgainstPoly3D highRhoFourierCuts true true shard_S21 HighRhoPoly3D.S21.entries = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem bridge_S22_ok :
    checkShardAgainstPoly3D highRhoFourierCuts true true shard_S22 HighRhoPoly3D.S22.entries = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem bridge_S23_ok :
    checkShardAgainstPoly3D highRhoFourierCuts true true shard_S23 HighRhoPoly3D.S23.entries = true := by
  decide +kernel

end YuQ9.Exterior.Claim5aDataB02


