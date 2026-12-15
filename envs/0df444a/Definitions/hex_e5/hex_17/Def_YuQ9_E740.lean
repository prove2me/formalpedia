-- Prove2me | Definitions.hex_e5.hex_17.Def_YuQ9_E740
-- name    : YuQ9_E740
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-15T02:39:49.720617+00:00
-- url     : https://prove2.me/theorems/e5175d25-92c5-558a-a53b-36a722a5dbb3

import Definitions.hex_87.hex_67.Def_YuQ9_E721
import Definitions.hex_7f.hex_14.Def_YuQ9_E719
import Definitions.hex_f5.hex_e6.Def_YuQ9_E732
import Definitions.hex_e4.hex_51.Def_YuQ9_E733
import Definitions.hex_76.hex_b8.Def_YuQ9_E734
import Definitions.hex_63.hex_f1.Def_YuQ9_E735
import Definitions.hex_c2.hex_bc.Def_YuQ9_E736
import Definitions.hex_2a.hex_28.Def_YuQ9_E737
import Definitions.hex_84.hex_02.Def_YuQ9_E738
import Definitions.hex_62.hex_49.Def_YuQ9_E739
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Exterior.Claim5aDataB01`: Pure-`Init` `decide +kernel` Bridge Check (Shards `S08..S15`)
-/

set_option autoImplicit false

namespace YuQ9.Exterior.Claim5aDataB01

open YuQ9.Cert.LeafPolyBridge
open YuQ9.Exterior.Claim5aData

set_option maxHeartbeats 1000000 in
theorem bridge_S08_ok :
    checkShardAgainstPoly3D highRhoFourierCuts true true shard_S08 HighRhoPoly3D.S08.entries = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem bridge_S09_ok :
    checkShardAgainstPoly3D highRhoFourierCuts true true shard_S09 HighRhoPoly3D.S09.entries = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem bridge_S10_ok :
    checkShardAgainstPoly3D highRhoFourierCuts true true shard_S10 HighRhoPoly3D.S10.entries = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem bridge_S11_ok :
    checkShardAgainstPoly3D highRhoFourierCuts true true shard_S11 HighRhoPoly3D.S11.entries = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem bridge_S12_ok :
    checkShardAgainstPoly3D highRhoFourierCuts true true shard_S12 HighRhoPoly3D.S12.entries = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem bridge_S13_ok :
    checkShardAgainstPoly3D highRhoFourierCuts true true shard_S13 HighRhoPoly3D.S13.entries = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem bridge_S14_ok :
    checkShardAgainstPoly3D highRhoFourierCuts true true shard_S14 HighRhoPoly3D.S14.entries = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem bridge_S15_ok :
    checkShardAgainstPoly3D highRhoFourierCuts true true shard_S15 HighRhoPoly3D.S15.entries = true := by
  decide +kernel

end YuQ9.Exterior.Claim5aDataB01


