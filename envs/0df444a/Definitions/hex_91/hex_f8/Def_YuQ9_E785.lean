-- Prove2me | Definitions.hex_91.hex_f8.Def_YuQ9_E785
-- name    : YuQ9_E785
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-15T04:05:04.344908+00:00
-- url     : https://prove2.me/theorems/91f8776d-c9a1-57b2-9794-73f04c9dbf75

import Definitions.hex_87.hex_67.Def_YuQ9_E721
import Definitions.hex_18.hex_61.Def_YuQ9_E777
import Definitions.hex_d9.hex_47.Def_YuQ9_E778
import Definitions.hex_55.hex_f5.Def_YuQ9_E779
import Definitions.hex_57.hex_f4.Def_YuQ9_E780
import Definitions.hex_73.hex_13.Def_YuQ9_E781
import Definitions.hex_1a.hex_f1.Def_YuQ9_E782
import Definitions.hex_e7.hex_e0.Def_YuQ9_E783
import Definitions.hex_a9.hex_c3.Def_YuQ9_E784
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Exterior.Claim5aDataB06`: Pure-`Init` `decide +kernel` Bridge Check (Shards `S48..S55`)
-/

set_option autoImplicit false

namespace YuQ9.Exterior.Claim5aDataB06

open YuQ9.Cert.LeafPolyBridge
open YuQ9.Exterior.Claim5aData

set_option maxHeartbeats 1000000 in
theorem bridge_S48_ok :
    checkShardAgainstPoly3D highRhoFourierCuts true true shard_S48 HighRhoPoly3D.S48.entries = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem bridge_S49_ok :
    checkShardAgainstPoly3D highRhoFourierCuts true true shard_S49 HighRhoPoly3D.S49.entries = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem bridge_S50_ok :
    checkShardAgainstPoly3D highRhoFourierCuts true true shard_S50 HighRhoPoly3D.S50.entries = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem bridge_S51_ok :
    checkShardAgainstPoly3D highRhoFourierCuts true true shard_S51 HighRhoPoly3D.S51.entries = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem bridge_S52_ok :
    checkShardAgainstPoly3D highRhoFourierCuts true true shard_S52 HighRhoPoly3D.S52.entries = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem bridge_S53_ok :
    checkShardAgainstPoly3D highRhoFourierCuts true true shard_S53 HighRhoPoly3D.S53.entries = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem bridge_S54_ok :
    checkShardAgainstPoly3D highRhoFourierCuts true true shard_S54 HighRhoPoly3D.S54.entries = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem bridge_S55_ok :
    checkShardAgainstPoly3D highRhoFourierCuts true true shard_S55 HighRhoPoly3D.S55.entries = true := by
  decide +kernel

end YuQ9.Exterior.Claim5aDataB06


