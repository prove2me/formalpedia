-- Prove2me | Definitions.hex_45.hex_da.Def_YuQ9_E767
-- name    : YuQ9_E767
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-15T03:33:25.53935+00:00
-- url     : https://prove2.me/theorems/45da71c1-a800-5328-862b-94cdf88d4e3b

import Definitions.hex_87.hex_67.Def_YuQ9_E721
import Definitions.hex_33.hex_53.Def_YuQ9_E720
import Definitions.hex_41.hex_aa.Def_YuQ9_E759
import Definitions.hex_ef.hex_9c.Def_YuQ9_E760
import Definitions.hex_60.hex_eb.Def_YuQ9_E761
import Definitions.hex_d0.hex_5d.Def_YuQ9_E762
import Definitions.hex_de.hex_ff.Def_YuQ9_E763
import Definitions.hex_df.hex_14.Def_YuQ9_E764
import Definitions.hex_26.hex_9b.Def_YuQ9_E765
import Definitions.hex_8f.hex_2c.Def_YuQ9_E766
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Exterior.Claim5aDataB04`: Pure-`Init` `decide +kernel` Bridge Check (Shards `S32..S39`)
-/

set_option autoImplicit false

namespace YuQ9.Exterior.Claim5aDataB04

open YuQ9.Cert.LeafPolyBridge
open YuQ9.Exterior.Claim5aData

set_option maxHeartbeats 1000000 in
theorem bridge_S32_ok :
    checkShardAgainstPoly3D highRhoFourierCuts true true shard_S32 HighRhoPoly3D.S32.entries = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem bridge_S33_ok :
    checkShardAgainstPoly3D highRhoFourierCuts true true shard_S33 HighRhoPoly3D.S33.entries = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem bridge_S34_ok :
    checkShardAgainstPoly3D highRhoFourierCuts true true shard_S34 HighRhoPoly3D.S34.entries = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem bridge_S35_ok :
    checkShardAgainstPoly3D highRhoFourierCuts true true shard_S35 HighRhoPoly3D.S35.entries = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem bridge_S36_ok :
    checkShardAgainstPoly3D highRhoFourierCuts true true shard_S36 HighRhoPoly3D.S36.entries = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem bridge_S37_ok :
    checkShardAgainstPoly3D highRhoFourierCuts true true shard_S37 HighRhoPoly3D.S37.entries = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem bridge_S38_ok :
    checkShardAgainstPoly3D highRhoFourierCuts true true shard_S38 HighRhoPoly3D.S38.entries = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem bridge_S39_ok :
    checkShardAgainstPoly3D highRhoFourierCuts true true shard_S39 HighRhoPoly3D.S39.entries = true := by
  decide +kernel

end YuQ9.Exterior.Claim5aDataB04


