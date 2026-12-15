-- Prove2me | Definitions.hex_a3.hex_f8.Def_YuQ9_E722
-- name    : YuQ9_E722
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-15T02:07:34.019812+00:00
-- url     : https://prove2.me/theorems/a3f8ca64-4226-567e-b41d-36f6be3bd801

import Definitions.hex_87.hex_67.Def_YuQ9_E721
import Definitions.hex_7f.hex_14.Def_YuQ9_E719
import Definitions.hex_33.hex_53.Def_YuQ9_E720
import Definitions.hex_61.hex_ed.Def_YuQ9_E700
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Exterior.Claim5aDataGrid`: Pure-`Init` Claim 5a 3-Slab Partition Cover (1,717 Leaves)

Verifies all `300` root trees (`1,717` leaves: `230` non-Fourier exclusions, `36` `fourier_w1d`
exclusions, `1,451` certified leaves) via `decide +kernel` across `3` contiguous `r`-slabs.
ZERO Mathlib imports, ZERO `HighRhoPoly3D` imports, ZERO `native_decide`, ZERO `sorry`.
-/

set_option autoImplicit false

namespace YuQ9.Exterior.Claim5aData

open YuQ9.Cert
open YuQ9.Cert.LeafPolyBridge

def highRhoLeafShards : List (List CertLeafData) := [
  shard_S00, shard_S01, shard_S02, shard_S03, shard_S04, shard_S05, shard_S06, shard_S07, shard_S08, shard_S09, shard_S10, shard_S11, shard_S12, shard_S13, shard_S14, shard_S15, shard_S16, shard_S17, shard_S18, shard_S19, shard_S20, shard_S21, shard_S22, shard_S23, shard_S24, shard_S25, shard_S26, shard_S27, shard_S28, shard_S29, shard_S30, shard_S31, shard_S32, shard_S33, shard_S34, shard_S35, shard_S36, shard_S37, shard_S38, shard_S39, shard_S40, shard_S41, shard_S42, shard_S43, shard_S44, shard_S45, shard_S46, shard_S47, shard_S48, shard_S49, shard_S50, shard_S51, shard_S52, shard_S53, shard_S54, shard_S55, shard_S56, shard_S57, shard_S58, shard_S59, shard_S60, shard_S61, shard_S62, shard_S63
]

private def bPartHR : List QInt := [⟨0, 1⟩, ⟨3, 32⟩, ⟨3, 16⟩, ⟨9, 32⟩, ⟨3, 8⟩, ⟨15, 32⟩, ⟨9, 16⟩, ⟨21, 32⟩, ⟨3, 4⟩, ⟨27, 32⟩, ⟨15, 16⟩]
private def vPartHR : List QInt := [⟨0, 1⟩, ⟨29, 320⟩, ⟨29, 160⟩, ⟨87, 320⟩, ⟨29, 80⟩, ⟨29, 64⟩, ⟨87, 160⟩, ⟨203, 320⟩, ⟨29, 40⟩, ⟨261, 320⟩, ⟨29, 32⟩]

def slab0Box : Box3D := ⟨⟨15, 16⟩, ⟨191, 200⟩, ⟨0, 1⟩, ⟨15, 16⟩, ⟨0, 1⟩, ⟨29, 32⟩⟩
def slab0Grid : RootGrid3D ExtLeaf :=
{
  rPart := [⟨15, 16⟩, ⟨191, 200⟩]
  bPart := bPartHR
  vPart := vPartHR
  trees := [
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .split .axisR ⟨757, 800⟩ (.leaf (.cert 20 0)) (.leaf (.cert 6 0)),
    .split .axisR ⟨757, 800⟩ (.split .axisR ⟨1507, 1600⟩ (.leaf (.cert 17 0)) (.leaf (.cert 1 0))) (.leaf (.cert 4 0)),
    .split .axisR ⟨757, 800⟩ (.split .axisR ⟨1507, 1600⟩ (.leaf (.cert 13 0)) (.leaf (.cert 14 0))) (.split .axisR ⟨1521, 1600⟩ (.leaf (.cert 15 0)) (.leaf (.cert 16 0))),
    .split .axisR ⟨757, 800⟩ (.leaf (.cert 3 0)) (.split .axisR ⟨1521, 1600⟩ (.leaf (.cert 12 0)) (.leaf (.cert 11 0))),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .split .axisR ⟨757, 800⟩ (.leaf (.cert 34 0)) (.leaf (.cert 35 0)),
    .split .axisR ⟨757, 800⟩ (.leaf (.cert 36 0)) (.leaf (.cert 37 0)),
    .split .axisR ⟨757, 800⟩ (.split .axisR ⟨1507, 1600⟩ (.leaf (.cert 38 0)) (.leaf (.cert 39 0))) (.split .axisR ⟨1521, 1600⟩ (.leaf (.cert 40 0)) (.leaf (.cert 41 0))),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .split .axisR ⟨757, 800⟩ (.leaf (.cert 42 0)) (.leaf (.cert 43 0)),
    .split .axisR ⟨757, 800⟩ (.leaf (.cert 44 0)) (.leaf (.cert 45 0)),
    .split .axisR ⟨757, 800⟩ (.leaf (.cert 46 0)) (.split .axisR ⟨1521, 1600⟩ (.leaf (.cert 47 0)) (.leaf (.cert 48 0))),
    .split .axisR ⟨757, 800⟩ (.split .axisR ⟨1507, 1600⟩ (.leaf (.cert 49 0)) (.leaf (.cert 50 0))) (.split .axisR ⟨1521, 1600⟩ (.leaf (.cert 51 0)) (.leaf (.cert 52 0))),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .split .axisR ⟨757, 800⟩ (.leaf (.cert 53 0)) (.leaf (.cert 54 0)),
    .split .axisR ⟨757, 800⟩ (.leaf (.cert 55 0)) (.leaf (.cert 56 0)),
    .split .axisR ⟨757, 800⟩ (.leaf (.cert 57 0)) (.leaf (.cert 58 0)),
    .split .axisR ⟨757, 800⟩ (.split .axisR ⟨1507, 1600⟩ (.leaf (.cert 59 0)) (.leaf (.cert 60 0))) (.split .axisR ⟨1521, 1600⟩ (.leaf (.cert 61 0)) (.leaf (.cert 62 0))),
    .split .axisB ⟨21, 64⟩ (.split .axisR ⟨757, 800⟩ (.split .axisR ⟨1507, 1600⟩ (.leaf (.cert 63 0)) (.leaf (.cert 2 0))) (.split .axisR ⟨1521, 1600⟩ (.leaf (.cert 5 0)) (.leaf (.cert 9 0)))) (.split .axisV ⟨377, 640⟩ (.split .axisR ⟨757, 800⟩ (.split .axisR ⟨1507, 1600⟩ (.leaf (.cert 54 1)) (.leaf (.cert 55 1))) (.split .axisR ⟨1521, 1600⟩ (.leaf (.cert 56 1)) (.leaf (.cert 34 1)))) (.split .axisB ⟨45, 128⟩ (.split .axisR ⟨757, 800⟩ (.leaf (.cert 10 0)) (.leaf (.cert 30 0))) (.split .axisV ⟨783, 1280⟩ (.leaf (.exclFourier 0)) (.leaf (.exclNonFourier))))),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .split .axisR ⟨757, 800⟩ (.leaf (.cert 31 0)) (.leaf (.cert 32 0)),
    .split .axisR ⟨757, 800⟩ (.leaf (.cert 33 0)) (.leaf (.cert 8 0)),
    .split .axisR ⟨757, 800⟩ (.leaf (.cert 20 1)) (.leaf (.cert 24 0)),
    .split .axisR ⟨757, 800⟩ (.leaf (.cert 25 0)) (.split .axisR ⟨1521, 1600⟩ (.leaf (.cert 26 0)) (.leaf (.cert 27 0))),
    .split .axisB ⟨27, 64⟩ (.split .axisR ⟨757, 800⟩ (.split .axisR ⟨1507, 1600⟩ (.leaf (.cert 35 1)) (.leaf (.cert 11 1))) (.split .axisR ⟨1521, 1600⟩ (.leaf (.cert 34 2)) (.leaf (.cert 28 0)))) (.split .axisV ⟨319, 640⟩ (.split .axisR ⟨757, 800⟩ (.leaf (.cert 28 1)) (.leaf (.cert 29 0))) (.split .axisB ⟨57, 128⟩ (.split .axisR ⟨757, 800⟩ (.leaf (.cert 6 1)) (.split .axisR ⟨1521, 1600⟩ (.leaf (.cert 36 1)) (.leaf (.cert 37 1)))) (.split .axisV ⟨667, 1280⟩ (.split .axisR ⟨757, 800⟩ (.leaf (.cert 54 2)) (.leaf (.cert 7 0))) (.leaf (.exclFourier 1))))),
    .split .axisB ⟨27, 64⟩ (.split .axisV ⟨377, 640⟩ (.split .axisB ⟨51, 128⟩ (.split .axisR ⟨757, 800⟩ (.leaf (.cert 29 1)) (.leaf (.cert 17 1))) (.split .axisV ⟨145, 256⟩ (.split .axisR ⟨757, 800⟩ (.leaf (.cert 18 0)) (.leaf (.cert 43 1))) (.leaf (.exclFourier 2)))) (.split .axisB ⟨51, 128⟩ (.split .axisV ⟨783, 1280⟩ (.leaf (.cert 35 2)) (.leaf (.exclNonFourier))) (.leaf (.cert 36 2)))) (.split .axisV ⟨377, 640⟩ (.split .axisB ⟨57, 128⟩ (.split .axisV ⟨145, 256⟩ (.leaf (.exclFourier 3)) (.leaf (.cert 37 2))) (.split .axisV ⟨145, 256⟩ (.leaf (.cert 38 1)) (.leaf (.exclNonFourier)))) (.leaf (.exclNonFourier))),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .split .axisR ⟨757, 800⟩ (.leaf (.cert 19 0)) (.leaf (.cert 21 0)),
    .split .axisR ⟨757, 800⟩ (.leaf (.cert 22 0)) (.leaf (.cert 23 0)),
    .split .axisR ⟨757, 800⟩ (.leaf (.cert 1 1)) (.leaf (.cert 4 1)),
    .split .axisR ⟨757, 800⟩ (.leaf (.cert 39 1)) (.leaf (.cert 13 1)),
    .split .axisB ⟨33, 64⟩ (.split .axisR ⟨757, 800⟩ (.leaf (.cert 40 1)) (.leaf (.cert 14 1))) (.split .axisV ⟨261, 640⟩ (.split .axisR ⟨757, 800⟩ (.leaf (.cert 41 1)) (.leaf (.cert 15 1))) (.split .axisB ⟨69, 128⟩ (.split .axisR ⟨757, 800⟩ (.leaf (.cert 16 1)) (.leaf (.cert 3 1))) (.split .axisV ⟨551, 1280⟩ (.split .axisR ⟨757, 800⟩ (.leaf (.cert 12 1)) (.leaf (.cert 57 1))) (.split .axisB ⟨141, 256⟩ (.split .axisV ⟨1131, 2560⟩ (.split .axisR ⟨757, 800⟩ (.leaf (.cert 11 2)) (.leaf (.cert 34 3))) (.split .axisR ⟨757, 800⟩ (.leaf (.cert 35 3)) (.leaf (.cert 36 3)))) (.split .axisV ⟨1131, 2560⟩ (.split .axisR ⟨757, 800⟩ (.leaf (.cert 37 3)) (.leaf (.cert 38 2))) (.leaf (.cert 14 2))))))),
    .split .axisB ⟨33, 64⟩ (.split .axisV ⟨319, 640⟩ (.split .axisB ⟨63, 128⟩ (.split .axisR ⟨757, 800⟩ (.leaf (.cert 42 1)) (.leaf (.cert 39 2))) (.split .axisV ⟨609, 1280⟩ (.split .axisR ⟨757, 800⟩ (.leaf (.cert 38 3)) (.leaf (.cert 40 2))) (.split .axisB ⟨129, 256⟩ (.split .axisV ⟨1247, 2560⟩ (.split .axisR ⟨757, 800⟩ (.leaf (.cert 39 3)) (.leaf (.cert 21 1))) (.split .axisR ⟨757, 800⟩ (.leaf (.cert 58 1)) (.leaf (.cert 40 3)))) (.split .axisV ⟨1247, 2560⟩ (.split .axisR ⟨757, 800⟩ (.leaf (.cert 59 1)) (.leaf (.cert 41 2))) (.split .axisR ⟨757, 800⟩ (.leaf (.cert 55 2)) (.leaf (.cert 60 1))))))) (.split .axisB ⟨63, 128⟩ (.split .axisV ⟨667, 1280⟩ (.split .axisB ⟨123, 256⟩ (.split .axisV ⟨261, 512⟩ (.split .axisR ⟨757, 800⟩ (.leaf (.cert 42 2)) (.leaf (.cert 41 3))) (.leaf (.exclFourier 4))) (.split .axisV ⟨261, 512⟩ (.split .axisR ⟨757, 800⟩ (.leaf (.cert 61 1)) (.leaf (.cert 43 2))) (.leaf (.exclFourier 5)))) (.leaf (.exclFourier 6))) (.split .axisV ⟨667, 1280⟩ (.split .axisB ⟨129, 256⟩ (.split .axisV ⟨261, 512⟩ (.split .axisR ⟨757, 800⟩ (.leaf (.cert 56 2)) (.leaf (.cert 57 2))) (.leaf (.exclNonFourier))) (.leaf (.exclNonFourier))) (.leaf (.exclNonFourier))))) (.split .axisV ⟨319, 640⟩ (.split .axisB ⟨69, 128⟩ (.split .axisV ⟨609, 1280⟩ (.split .axisB ⟨135, 256⟩ (.split .axisV ⟨1189, 2560⟩ (.split .axisR ⟨757, 800⟩ (.leaf (.cert 42 3)) (.leaf (.cert 30 1))) (.split .axisR ⟨757, 800⟩ (.leaf (.cert 58 2)) (.leaf (.cert 31 1)))) (.split .axisV ⟨1189, 2560⟩ (.split .axisR ⟨757, 800⟩ (.leaf (.cert 43 3)) (.leaf (.cert 44 1))) (.leaf (.cert 15 2)))) (.split .axisB ⟨135, 256⟩ (.split .axisV ⟨1247, 2560⟩ (.split .axisR ⟨757, 800⟩ (.leaf (.cert 59 2)) (.leaf (.cert 60 2))) (.leaf (.exclNonFourier))) (.leaf (.exclNonFourier)))) (.split .axisV ⟨609, 1280⟩ (.leaf (.cert 16 2)) (.leaf (.exclNonFourier)))) (.leaf (.exclNonFourier))),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .split .axisR ⟨757, 800⟩ (.leaf (.cert 45 1)) (.leaf (.cert 46 1)),
    .split .axisR ⟨757, 800⟩ (.leaf (.cert 47 1)) (.split .axisR ⟨1521, 1600⟩ (.leaf (.cert 48 1)) (.leaf (.cert 49 1))),
    .split .axisR ⟨757, 800⟩ (.leaf (.cert 50 1)) (.split .axisR ⟨1521, 1600⟩ (.leaf (.cert 51 1)) (.leaf (.cert 52 1))),
    .split .axisB ⟨39, 64⟩ (.split .axisR ⟨757, 800⟩ (.leaf (.cert 53 1)) (.leaf (.cert 54 3))) (.split .axisV ⟨203, 640⟩ (.split .axisR ⟨757, 800⟩ (.leaf (.cert 55 3)) (.leaf (.cert 56 3))) (.split .axisB ⟨81, 128⟩ (.split .axisR ⟨757, 800⟩ (.leaf (.cert 57 3)) (.leaf (.cert 58 3))) (.split .axisV ⟨87, 256⟩ (.split .axisR ⟨757, 800⟩ (.leaf (.cert 59 3)) (.leaf (.cert 60 3))) (.split .axisB ⟨165, 256⟩ (.leaf (.cert 3 2)) (.leaf (.exclFourier 7)))))),
    .split .axisB ⟨39, 64⟩ (.split .axisV ⟨261, 640⟩ (.split .axisB ⟨75, 128⟩ (.split .axisR ⟨757, 800⟩ (.leaf (.cert 61 2)) (.leaf (.cert 44 2))) (.split .axisV ⟨493, 1280⟩ (.split .axisR ⟨757, 800⟩ (.leaf (.cert 62 1)) (.leaf (.cert 63 1))) (.split .axisB ⟨153, 256⟩ (.split .axisV ⟨203, 512⟩ (.split .axisR ⟨757, 800⟩ (.leaf (.cert 2 1)) (.leaf (.cert 5 1))) (.leaf (.cert 8 1))) (.leaf (.cert 4 2))))) (.split .axisB ⟨75, 128⟩ (.split .axisV ⟨551, 1280⟩ (.split .axisB ⟨147, 256⟩ (.split .axisV ⟨1073, 2560⟩ (.split .axisR ⟨757, 800⟩ (.leaf (.cert 9 1)) (.leaf (.cert 10 1))) (.leaf (.cert 12 2))) (.leaf (.cert 17 2))) (.split .axisB ⟨147, 256⟩ (.leaf (.cert 0 0)) (.leaf (.exclNonFourier)))) (.split .axisV ⟨551, 1280⟩ (.split .axisB ⟨153, 256⟩ (.split .axisV ⟨1073, 2560⟩ (.leaf (.cert 3 3)) (.leaf (.exclNonFourier))) (.leaf (.exclNonFourier))) (.leaf (.exclNonFourier))))) (.split .axisV ⟨261, 640⟩ (.split .axisB ⟨81, 128⟩ (.split .axisV ⟨493, 1280⟩ (.leaf (.cert 1 2)) (.leaf (.exclFourier 8))) (.leaf (.cert 32 1))) (.leaf (.exclNonFourier))),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .split .axisR ⟨757, 800⟩ (.leaf (.cert 30 2)) (.split .axisR ⟨1521, 1600⟩ (.leaf (.cert 31 2)) (.leaf (.cert 32 2))),
    .split .axisR ⟨757, 800⟩ (.split .axisR ⟨1507, 1600⟩ (.leaf (.cert 33 1)) (.leaf (.cert 8 2))) (.split .axisR ⟨1521, 1600⟩ (.leaf (.cert 20 2)) (.leaf (.cert 24 1))),
    .split .axisB ⟨45, 64⟩ (.split .axisR ⟨757, 800⟩ (.leaf (.cert 25 1)) (.split .axisR ⟨1521, 1600⟩ (.leaf (.cert 26 1)) (.leaf (.cert 27 1)))) (.split .axisV ⟨29, 128⟩ (.split .axisR ⟨757, 800⟩ (.leaf (.cert 28 2)) (.split .axisR ⟨1521, 1600⟩ (.leaf (.cert 29 2)) (.leaf (.cert 6 2)))) (.split .axisB ⟨93, 128⟩ (.split .axisR ⟨757, 800⟩ (.leaf (.cert 7 1)) (.leaf (.cert 17 3))) (.split .axisV ⟨319, 1280⟩ (.split .axisR ⟨757, 800⟩ (.leaf (.cert 18 1)) (.leaf (.cert 45 2))) (.leaf (.cert 46 2))))),
    .split .axisB ⟨45, 64⟩ (.split .axisV ⟨203, 640⟩ (.split .axisB ⟨87, 128⟩ (.split .axisR ⟨757, 800⟩ (.leaf (.cert 19 1)) (.leaf (.cert 21 2))) (.split .axisV ⟨377, 1280⟩ (.split .axisR ⟨757, 800⟩ (.leaf (.cert 22 1)) (.leaf (.cert 23 1))) (.leaf (.exclFourier 9)))) (.split .axisB ⟨87, 128⟩ (.split .axisV ⟨87, 256⟩ (.split .axisB ⟨171, 256⟩ (.split .axisV ⟨841, 2560⟩ (.split .axisR ⟨757, 800⟩ (.leaf (.cert 1 3)) (.leaf (.cert 4 3))) (.leaf (.cert 33 2))) (.leaf (.cert 8 3))) (.leaf (.cert 47 2))) (.leaf (.cert 11 3)))) (.split .axisV ⟨203, 640⟩ (.split .axisB ⟨93, 128⟩ (.split .axisV ⟨377, 1280⟩ (.leaf (.cert 28 3)) (.leaf (.cert 34 4))) (.leaf (.cert 35 4))) (.leaf (.exclNonFourier))),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .split .axisR ⟨757, 800⟩ (.split .axisR ⟨1507, 1600⟩ (.leaf (.cert 13 2)) (.leaf (.cert 14 3))) (.split .axisR ⟨1521, 1600⟩ (.leaf (.cert 48 2)) (.leaf (.cert 22 2))),
    .split .axisB ⟨51, 64⟩ (.split .axisR ⟨757, 800⟩ (.split .axisR ⟨1507, 1600⟩ (.leaf (.cert 15 3)) (.leaf (.cert 16 3))) (.split .axisR ⟨1521, 1600⟩ (.leaf (.cert 3 4)) (.leaf (.cert 12 3)))) (.split .axisV ⟨87, 640⟩ (.split .axisR ⟨757, 800⟩ (.split .axisR ⟨1507, 1600⟩ (.leaf (.cert 11 4)) (.leaf (.cert 34 5))) (.split .axisR ⟨1521, 1600⟩ (.leaf (.cert 35 5)) (.leaf (.cert 36 4)))) (.split .axisB ⟨105, 128⟩ (.split .axisV ⟨203, 1280⟩ (.split .axisR ⟨757, 800⟩ (.leaf (.cert 49 2)) (.split .axisR ⟨1521, 1600⟩ (.leaf (.cert 37 4)) (.leaf (.cert 38 4)))) (.split .axisB ⟨207, 256⟩ (.split .axisR ⟨757, 800⟩ (.leaf (.cert 50 2)) (.leaf (.cert 36 5))) (.leaf (.cert 37 5)))) (.split .axisV ⟨203, 1280⟩ (.split .axisB ⟨213, 256⟩ (.split .axisR ⟨757, 800⟩ (.leaf (.cert 38 5)) (.leaf (.cert 39 4))) (.leaf (.cert 40 4))) (.leaf (.cert 41 4))))),
    .split .axisB ⟨51, 64⟩ (.split .axisV ⟨29, 128⟩ (.split .axisB ⟨99, 128⟩ (.split .axisR ⟨757, 800⟩ (.leaf (.cert 39 5)) (.leaf (.cert 13 3))) (.split .axisV ⟨261, 1280⟩ (.split .axisB ⟨201, 256⟩ (.split .axisR ⟨757, 800⟩ (.leaf (.cert 40 5)) (.leaf (.cert 41 5))) (.leaf (.cert 42 4))) (.leaf (.cert 43 4)))) (.leaf (.cert 44 3))) (.leaf (.cert 45 3)),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .split .axisB ⟨57, 64⟩ (.split .axisR ⟨757, 800⟩ (.split .axisR ⟨1507, 1600⟩ (.leaf (.cert 42 5)) (.leaf (.cert 43 5))) (.split .axisR ⟨1521, 1600⟩ (.split .axisR ⟨607, 640⟩ (.leaf (.cert 44 4)) (.leaf (.cert 45 4))) (.split .axisR ⟨3049, 3200⟩ (.leaf (.cert 46 3)) (.leaf (.cert 47 3))))) (.split .axisV ⟨29, 640⟩ (.split .axisB ⟨117, 128⟩ (.split .axisR ⟨757, 800⟩ (.split .axisR ⟨1507, 1600⟩ (.leaf (.cert 23 2)) (.split .axisR ⟨3021, 3200⟩ (.leaf (.cert 48 3)) (.leaf (.cert 49 3)))) (.split .axisR ⟨1521, 1600⟩ (.split .axisR ⟨607, 640⟩ (.leaf (.cert 50 3)) (.leaf (.cert 51 2))) (.split .axisR ⟨3049, 3200⟩ (.leaf (.cert 52 2)) (.leaf (.cert 51 3))))) (.split .axisV ⟨29, 1280⟩ (.split .axisR ⟨757, 800⟩ (.split .axisR ⟨1507, 1600⟩ (.split .axisR ⟨3007, 3200⟩ (.leaf (.cert 53 2)) (.leaf (.cert 7 2))) (.split .axisR ⟨3021, 3200⟩ (.leaf (.cert 21 3)) (.leaf (.cert 54 4)))) (.split .axisR ⟨1521, 1600⟩ (.split .axisR ⟨607, 640⟩ (.leaf (.cert 55 4)) (.leaf (.cert 17 4))) (.split .axisR ⟨3049, 3200⟩ (.leaf (.cert 61 3)) (.leaf (.cert 62 2))))) (.split .axisB ⟨237, 256⟩ (.split .axisR ⟨757, 800⟩ (.split .axisR ⟨1507, 1600⟩ (.leaf (.cert 9 2)) (.split .axisR ⟨3021, 3200⟩ (.leaf (.cert 56 4)) (.leaf (.cert 57 4)))) (.split .axisR ⟨1521, 1600⟩ (.split .axisR ⟨607, 640⟩ (.leaf (.cert 58 4)) (.leaf (.cert 59 4))) (.split .axisR ⟨3049, 3200⟩ (.leaf (.cert 22 3)) (.leaf (.cert 63 2))))) (.split .axisV ⟨87, 2560⟩ (.split .axisR ⟨757, 800⟩ (.split .axisR ⟨1507, 1600⟩ (.split .axisR ⟨3007, 3200⟩ (.leaf (.cert 23 3)) (.leaf (.cert 52 3))) (.split .axisR ⟨3021, 3200⟩ (.leaf (.cert 53 3)) (.leaf (.cert 60 4)))) (.split .axisR ⟨1521, 1600⟩ (.split .axisR ⟨607, 640⟩ (.leaf (.cert 61 4)) (.leaf (.cert 62 3))) (.split .axisR ⟨3049, 3200⟩ (.leaf (.cert 63 3)) (.leaf (.cert 2 2))))) (.split .axisR ⟨757, 800⟩ (.split .axisR ⟨1507, 1600⟩ (.leaf (.cert 2 3)) (.leaf (.cert 30 3))) (.split .axisR ⟨1521, 1600⟩ (.leaf (.cert 31 3)) (.split .axisR ⟨3049, 3200⟩ (.leaf (.cert 62 4)) (.leaf (.cert 54 5))))))))) (.split .axisB ⟨117, 128⟩ (.split .axisV ⟨87, 1280⟩ (.split .axisR ⟨757, 800⟩ (.split .axisR ⟨1507, 1600⟩ (.leaf (.cert 63 4)) (.leaf (.cert 32 3))) (.split .axisR ⟨1521, 1600⟩ (.leaf (.cert 33 3)) (.leaf (.cert 8 4)))) (.split .axisB ⟨231, 256⟩ (.split .axisR ⟨757, 800⟩ (.leaf (.cert 46 4)) (.leaf (.cert 47 4))) (.leaf (.cert 48 4)))) (.split .axisV ⟨87, 1280⟩ (.split .axisB ⟨237, 256⟩ (.split .axisV ⟨29, 512⟩ (.split .axisR ⟨757, 800⟩ (.split .axisR ⟨1507, 1600⟩ (.leaf (.cert 28 4)) (.leaf (.cert 29 3))) (.split .axisR ⟨1521, 1600⟩ (.leaf (.cert 7 3)) (.leaf (.cert 49 4)))) (.split .axisR ⟨757, 800⟩ (.leaf (.cert 50 4)) (.leaf (.cert 51 4)))) (.split .axisV ⟨29, 512⟩ (.split .axisR ⟨757, 800⟩ (.leaf (.cert 52 4)) (.leaf (.cert 53 4))) (.leaf (.exclNonFourier)))) (.leaf (.cert 54 6))))),
    .split .axisB ⟨57, 64⟩ (.split .axisV ⟨87, 640⟩ (.split .axisB ⟨111, 128⟩ (.split .axisV ⟨29, 256⟩ (.split .axisR ⟨757, 800⟩ (.split .axisR ⟨1507, 1600⟩ (.leaf (.cert 5 2)) (.leaf (.cert 9 3))) (.split .axisR ⟨1521, 1600⟩ (.leaf (.cert 10 2)) (.leaf (.cert 30 4)))) (.split .axisB ⟨219, 256⟩ (.split .axisR ⟨757, 800⟩ (.leaf (.cert 55 5)) (.leaf (.cert 56 5))) (.leaf (.cert 57 5)))) (.split .axisV ⟨29, 256⟩ (.split .axisB ⟨225, 256⟩ (.split .axisR ⟨757, 800⟩ (.leaf (.cert 58 5)) (.leaf (.cert 59 5))) (.leaf (.cert 60 5))) (.leaf (.cert 61 5)))) (.leaf (.cert 62 5))) (.leaf (.cert 63 5)),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier)
  ]
}

set_option maxHeartbeats 1000000 in
theorem slab0_ok :
    checkRootGrid3D (checkExtLeaf true true highRhoFourierExcls highRhoLeafShards) slab0Box slab0Grid = true := by
  decide +kernel

def slab1Box : Box3D := ⟨⟨191, 200⟩, ⟨389, 400⟩, ⟨0, 1⟩, ⟨15, 16⟩, ⟨0, 1⟩, ⟨29, 32⟩⟩
def slab1Grid : RootGrid3D ExtLeaf :=
{
  rPart := [⟨191, 200⟩, ⟨389, 400⟩]
  bPart := bPartHR
  vPart := vPartHR
  trees := [
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .split .axisR ⟨771, 800⟩ (.leaf (.cert 31 4)) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 32 4)) (.leaf (.cert 33 4))),
    .split .axisR ⟨771, 800⟩ (.split .axisR ⟨307, 320⟩ (.leaf (.cert 8 5)) (.leaf (.cert 20 3))) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 24 2)) (.leaf (.cert 25 2))),
    .split .axisR ⟨771, 800⟩ (.split .axisR ⟨307, 320⟩ (.leaf (.cert 26 2)) (.leaf (.cert 27 2))) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 28 5)) (.leaf (.cert 29 4))),
    .split .axisR ⟨771, 800⟩ (.split .axisR ⟨307, 320⟩ (.leaf (.cert 6 3)) (.leaf (.cert 7 4))) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 17 5)) (.leaf (.cert 18 2))),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .split .axisR ⟨771, 800⟩ (.leaf (.cert 19 2)) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 21 4)) (.leaf (.cert 22 4))),
    .split .axisR ⟨771, 800⟩ (.split .axisR ⟨307, 320⟩ (.leaf (.cert 23 4)) (.leaf (.cert 1 4))) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 4 4)) (.leaf (.cert 13 4))),
    .split .axisR ⟨771, 800⟩ (.split .axisR ⟨307, 320⟩ (.leaf (.cert 14 4)) (.leaf (.cert 15 4))) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 16 4)) (.leaf (.cert 3 5))),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .split .axisR ⟨771, 800⟩ (.leaf (.cert 12 4)) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 11 5)) (.leaf (.cert 34 6))),
    .split .axisR ⟨771, 800⟩ (.leaf (.cert 35 6)) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 36 6)) (.leaf (.cert 37 6))),
    .split .axisR ⟨771, 800⟩ (.split .axisR ⟨307, 320⟩ (.leaf (.cert 38 6)) (.leaf (.cert 39 6))) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 40 6)) (.leaf (.cert 41 6))),
    .split .axisR ⟨771, 800⟩ (.split .axisR ⟨307, 320⟩ (.leaf (.cert 42 6)) (.leaf (.cert 43 6))) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 44 5)) (.leaf (.cert 45 5))),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .split .axisR ⟨771, 800⟩ (.leaf (.cert 46 5)) (.leaf (.cert 47 5)),
    .split .axisR ⟨771, 800⟩ (.leaf (.cert 48 5)) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 49 5)) (.leaf (.cert 50 5))),
    .split .axisR ⟨771, 800⟩ (.split .axisR ⟨307, 320⟩ (.leaf (.cert 51 5)) (.leaf (.cert 52 5))) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 53 5)) (.leaf (.cert 54 7))),
    .split .axisR ⟨771, 800⟩ (.split .axisR ⟨307, 320⟩ (.leaf (.cert 55 6)) (.leaf (.cert 56 6))) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 57 6)) (.leaf (.cert 58 6))),
    .split .axisB ⟨21, 64⟩ (.split .axisR ⟨771, 800⟩ (.split .axisR ⟨307, 320⟩ (.leaf (.cert 59 6)) (.split .axisR ⟨3077, 3200⟩ (.leaf (.cert 60 6)) (.leaf (.cert 61 6)))) (.split .axisR ⟨1549, 1600⟩ (.split .axisR ⟨3091, 3200⟩ (.leaf (.cert 62 6)) (.leaf (.cert 63 6))) (.split .axisR ⟨621, 640⟩ (.leaf (.cert 2 4)) (.leaf (.cert 5 3))))) (.split .axisV ⟨377, 640⟩ (.split .axisR ⟨771, 800⟩ (.split .axisR ⟨307, 320⟩ (.leaf (.cert 29 5)) (.leaf (.cert 55 7))) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 9 4)) (.leaf (.cert 10 3)))) (.split .axisB ⟨45, 128⟩ (.split .axisR ⟨771, 800⟩ (.leaf (.cert 30 5)) (.leaf (.cert 31 5))) (.split .axisV ⟨783, 1280⟩ (.leaf (.exclFourier 0)) (.leaf (.exclNonFourier))))),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .split .axisR ⟨771, 800⟩ (.leaf (.cert 32 5)) (.leaf (.cert 33 5)),
    .split .axisR ⟨771, 800⟩ (.leaf (.cert 8 6)) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 20 4)) (.leaf (.cert 24 3))),
    .split .axisR ⟨771, 800⟩ (.split .axisR ⟨307, 320⟩ (.leaf (.cert 25 3)) (.leaf (.cert 26 3))) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 27 3)) (.leaf (.cert 28 6))),
    .split .axisR ⟨771, 800⟩ (.split .axisR ⟨307, 320⟩ (.leaf (.cert 29 6)) (.leaf (.cert 6 4))) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 7 5)) (.leaf (.cert 17 6))),
    .split .axisB ⟨27, 64⟩ (.split .axisR ⟨771, 800⟩ (.split .axisR ⟨307, 320⟩ (.leaf (.cert 21 5)) (.leaf (.cert 7 6))) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 18 3)) (.leaf (.cert 19 3)))) (.split .axisV ⟨319, 640⟩ (.split .axisR ⟨771, 800⟩ (.split .axisR ⟨307, 320⟩ (.leaf (.cert 22 5)) (.leaf (.cert 21 6))) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 23 5)) (.leaf (.cert 24 4)))) (.split .axisB ⟨57, 128⟩ (.split .axisR ⟨771, 800⟩ (.split .axisR ⟨307, 320⟩ (.leaf (.cert 21 7)) (.leaf (.cert 25 4))) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 22 6)) (.leaf (.cert 23 6)))) (.split .axisV ⟨667, 1280⟩ (.split .axisR ⟨771, 800⟩ (.split .axisR ⟨307, 320⟩ (.leaf (.cert 26 4)) (.leaf (.cert 24 5))) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 27 4)) (.leaf (.cert 24 6)))) (.leaf (.exclFourier 1))))),
    .split .axisB ⟨27, 64⟩ (.split .axisV ⟨377, 640⟩ (.split .axisB ⟨51, 128⟩ (.split .axisR ⟨771, 800⟩ (.split .axisR ⟨307, 320⟩ (.leaf (.cert 25 5)) (.leaf (.cert 26 5))) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 9 5)) (.leaf (.cert 22 7)))) (.split .axisV ⟨145, 256⟩ (.split .axisR ⟨771, 800⟩ (.leaf (.cert 23 7)) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 27 5)) (.leaf (.cert 18 4)))) (.leaf (.exclFourier 2)))) (.split .axisB ⟨51, 128⟩ (.split .axisV ⟨783, 1280⟩ (.leaf (.cert 18 5)) (.leaf (.exclNonFourier))) (.leaf (.cert 25 6)))) (.split .axisV ⟨377, 640⟩ (.split .axisB ⟨57, 128⟩ (.split .axisV ⟨145, 256⟩ (.leaf (.exclFourier 3)) (.leaf (.cert 19 4))) (.split .axisV ⟨145, 256⟩ (.leaf (.exclFourier 10)) (.leaf (.exclNonFourier)))) (.leaf (.exclNonFourier))),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .split .axisR ⟨771, 800⟩ (.leaf (.cert 1 5)) (.leaf (.cert 4 5)),
    .split .axisR ⟨771, 800⟩ (.leaf (.cert 13 5)) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 14 5)) (.leaf (.cert 15 5))),
    .split .axisR ⟨771, 800⟩ (.split .axisR ⟨307, 320⟩ (.leaf (.cert 16 5)) (.leaf (.cert 3 6))) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 12 5)) (.leaf (.cert 0 1))),
    .split .axisR ⟨771, 800⟩ (.split .axisR ⟨307, 320⟩ (.leaf (.cert 11 6)) (.leaf (.cert 34 7))) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 35 7)) (.leaf (.cert 19 5))),
    .split .axisB ⟨33, 64⟩ (.split .axisR ⟨771, 800⟩ (.split .axisR ⟨307, 320⟩ (.leaf (.cert 36 7)) (.leaf (.cert 37 7))) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 38 7)) (.leaf (.cert 20 5)))) (.split .axisV ⟨261, 640⟩ (.split .axisR ⟨771, 800⟩ (.split .axisR ⟨307, 320⟩ (.leaf (.cert 39 7)) (.leaf (.cert 40 7))) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 41 7)) (.leaf (.cert 42 7)))) (.split .axisB ⟨69, 128⟩ (.split .axisR ⟨771, 800⟩ (.split .axisR ⟨307, 320⟩ (.leaf (.cert 20 6)) (.leaf (.cert 43 7))) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 44 6)) (.leaf (.cert 45 6)))) (.split .axisV ⟨551, 1280⟩ (.split .axisR ⟨771, 800⟩ (.leaf (.cert 34 8)) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 46 6)) (.leaf (.cert 47 6)))) (.split .axisB ⟨141, 256⟩ (.split .axisV ⟨1131, 2560⟩ (.split .axisR ⟨771, 800⟩ (.leaf (.cert 48 6)) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 49 6)) (.leaf (.cert 50 6)))) (.split .axisR ⟨771, 800⟩ (.leaf (.cert 51 6)) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 52 6)) (.leaf (.cert 53 6))))) (.split .axisV ⟨1131, 2560⟩ (.split .axisR ⟨771, 800⟩ (.leaf (.cert 54 8)) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 55 8)) (.leaf (.cert 56 7)))) (.leaf (.cert 2 5))))))),
    .split .axisB ⟨33, 64⟩ (.split .axisV ⟨319, 640⟩ (.split .axisB ⟨63, 128⟩ (.split .axisR ⟨771, 800⟩ (.split .axisR ⟨307, 320⟩ (.leaf (.cert 24 7)) (.leaf (.cert 57 7))) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 6 5)) (.leaf (.cert 17 7)))) (.split .axisV ⟨609, 1280⟩ (.split .axisR ⟨771, 800⟩ (.split .axisR ⟨307, 320⟩ (.leaf (.cert 6 6)) (.leaf (.cert 58 7))) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 59 7)) (.leaf (.cert 60 7)))) (.split .axisB ⟨129, 256⟩ (.split .axisV ⟨1247, 2560⟩ (.split .axisR ⟨771, 800⟩ (.split .axisR ⟨307, 320⟩ (.leaf (.cert 17 8)) (.leaf (.cert 4 6))) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 61 7)) (.leaf (.cert 62 7)))) (.split .axisR ⟨771, 800⟩ (.leaf (.cert 44 7)) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 25 7)) (.leaf (.cert 63 7))))) (.split .axisV ⟨1247, 2560⟩ (.split .axisR ⟨771, 800⟩ (.leaf (.cert 13 6)) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 2 6)) (.leaf (.cert 5 4)))) (.split .axisR ⟨771, 800⟩ (.leaf (.cert 4 7)) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 13 7)) (.leaf (.cert 14 6)))))))) (.split .axisB ⟨63, 128⟩ (.split .axisV ⟨667, 1280⟩ (.split .axisB ⟨123, 256⟩ (.split .axisV ⟨261, 512⟩ (.split .axisR ⟨771, 800⟩ (.split .axisR ⟨307, 320⟩ (.leaf (.cert 15 6)) (.leaf (.cert 16 6))) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 18 6)) (.leaf (.cert 3 7)))) (.leaf (.exclFourier 4))) (.split .axisV ⟨261, 512⟩ (.split .axisR ⟨771, 800⟩ (.split .axisR ⟨307, 320⟩ (.leaf (.cert 12 6)) (.leaf (.cert 54 9))) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 19 6)) (.leaf (.cert 13 8)))) (.leaf (.exclFourier 5)))) (.leaf (.exclFourier 6))) (.split .axisV ⟨667, 1280⟩ (.split .axisB ⟨129, 256⟩ (.split .axisV ⟨261, 512⟩ (.split .axisR ⟨771, 800⟩ (.leaf (.cert 14 7)) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 43 8)) (.leaf (.cert 55 9)))) (.leaf (.exclNonFourier))) (.leaf (.exclNonFourier))) (.leaf (.exclNonFourier))))) (.split .axisV ⟨319, 640⟩ (.split .axisB ⟨69, 128⟩ (.split .axisV ⟨609, 1280⟩ (.split .axisB ⟨135, 256⟩ (.split .axisV ⟨1189, 2560⟩ (.split .axisR ⟨771, 800⟩ (.leaf (.cert 9 6)) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 10 4)) (.leaf (.cert 30 6)))) (.split .axisR ⟨771, 800⟩ (.leaf (.cert 31 6)) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 32 6)) (.leaf (.cert 33 6))))) (.split .axisV ⟨1189, 2560⟩ (.split .axisR ⟨771, 800⟩ (.leaf (.cert 8 7)) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 20 7)) (.leaf (.cert 24 8)))) (.split .axisR ⟨771, 800⟩ (.leaf (.cert 15 7)) (.leaf (.cert 5 5))))) (.split .axisB ⟨135, 256⟩ (.split .axisV ⟨1247, 2560⟩ (.split .axisR ⟨771, 800⟩ (.leaf (.cert 16 7)) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 44 8)) (.leaf (.cert 45 7)))) (.leaf (.exclNonFourier))) (.leaf (.exclNonFourier)))) (.split .axisV ⟨609, 1280⟩ (.leaf (.cert 9 7)) (.leaf (.exclNonFourier)))) (.leaf (.exclNonFourier))),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .split .axisR ⟨771, 800⟩ (.leaf (.cert 25 8)) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 26 6)) (.leaf (.cert 27 6))),
    .split .axisR ⟨771, 800⟩ (.split .axisR ⟨307, 320⟩ (.leaf (.cert 28 7)) (.leaf (.cert 29 7))) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 6 7)) (.leaf (.cert 7 7))),
    .split .axisR ⟨771, 800⟩ (.split .axisR ⟨307, 320⟩ (.leaf (.cert 17 9)) (.leaf (.cert 18 7))) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 19 7)) (.leaf (.cert 21 8))),
    .split .axisB ⟨39, 64⟩ (.split .axisR ⟨771, 800⟩ (.split .axisR ⟨307, 320⟩ (.leaf (.cert 22 8)) (.leaf (.cert 23 8))) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 1 6)) (.leaf (.cert 4 8)))) (.split .axisV ⟨203, 640⟩ (.split .axisR ⟨771, 800⟩ (.split .axisR ⟨307, 320⟩ (.leaf (.cert 13 9)) (.leaf (.cert 14 8))) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 15 8)) (.leaf (.cert 16 8)))) (.split .axisB ⟨81, 128⟩ (.split .axisR ⟨771, 800⟩ (.split .axisR ⟨307, 320⟩ (.leaf (.cert 56 8)) (.leaf (.cert 3 8))) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 12 7)) (.leaf (.cert 0 2)))) (.split .axisV ⟨87, 256⟩ (.split .axisR ⟨771, 800⟩ (.split .axisR ⟨307, 320⟩ (.leaf (.cert 46 7)) (.leaf (.cert 11 7))) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 34 9)) (.leaf (.cert 35 8)))) (.split .axisB ⟨165, 256⟩ (.leaf (.cert 2 7)) (.leaf (.exclFourier 7)))))),
    .split .axisB ⟨39, 64⟩ (.split .axisV ⟨261, 640⟩ (.split .axisB ⟨75, 128⟩ (.split .axisR ⟨771, 800⟩ (.split .axisR ⟨307, 320⟩ (.leaf (.cert 57 8)) (.leaf (.cert 36 8))) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 37 8)) (.leaf (.cert 38 8)))) (.split .axisV ⟨493, 1280⟩ (.split .axisR ⟨771, 800⟩ (.leaf (.cert 14 9)) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 39 8)) (.leaf (.cert 40 8)))) (.split .axisB ⟨153, 256⟩ (.split .axisV ⟨203, 512⟩ (.split .axisR ⟨771, 800⟩ (.leaf (.cert 41 8)) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 42 8)) (.leaf (.cert 43 9)))) (.leaf (.cert 10 5))) (.leaf (.cert 30 7))))) (.split .axisB ⟨75, 128⟩ (.split .axisV ⟨551, 1280⟩ (.split .axisB ⟨147, 256⟩ (.split .axisV ⟨1073, 2560⟩ (.split .axisR ⟨771, 800⟩ (.leaf (.cert 44 9)) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 45 8)) (.leaf (.cert 46 8)))) (.split .axisR ⟨771, 800⟩ (.leaf (.cert 47 7)) (.leaf (.cert 31 7)))) (.leaf (.cert 32 7))) (.split .axisB ⟨147, 256⟩ (.leaf (.cert 33 7)) (.leaf (.exclNonFourier)))) (.split .axisV ⟨551, 1280⟩ (.split .axisB ⟨153, 256⟩ (.split .axisV ⟨1073, 2560⟩ (.leaf (.cert 24 9)) (.leaf (.exclNonFourier))) (.leaf (.exclNonFourier))) (.leaf (.exclNonFourier))))) (.split .axisV ⟨261, 640⟩ (.split .axisB ⟨81, 128⟩ (.split .axisV ⟨493, 1280⟩ (.leaf (.cert 8 8)) (.leaf (.exclFourier 8))) (.leaf (.cert 58 8))) (.leaf (.exclNonFourier))),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .split .axisR ⟨771, 800⟩ (.split .axisR ⟨307, 320⟩ (.leaf (.cert 48 7)) (.leaf (.cert 49 7))) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 50 7)) (.leaf (.cert 51 7))),
    .split .axisR ⟨771, 800⟩ (.split .axisR ⟨307, 320⟩ (.leaf (.cert 52 7)) (.leaf (.cert 53 7))) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 54 10)) (.split .axisR ⟨621, 640⟩ (.leaf (.cert 55 10)) (.leaf (.cert 56 9)))),
    .split .axisB ⟨45, 64⟩ (.split .axisR ⟨771, 800⟩ (.split .axisR ⟨307, 320⟩ (.leaf (.cert 57 9)) (.leaf (.cert 58 9))) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 59 8)) (.leaf (.cert 60 8)))) (.split .axisV ⟨29, 128⟩ (.split .axisR ⟨771, 800⟩ (.split .axisR ⟨307, 320⟩ (.leaf (.cert 61 8)) (.leaf (.cert 62 8))) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 63 8)) (.leaf (.cert 2 8)))) (.split .axisB ⟨93, 128⟩ (.split .axisR ⟨771, 800⟩ (.split .axisR ⟨307, 320⟩ (.leaf (.cert 5 6)) (.leaf (.cert 9 8))) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 10 6)) (.leaf (.cert 30 8)))) (.split .axisV ⟨319, 1280⟩ (.split .axisR ⟨771, 800⟩ (.split .axisR ⟨307, 320⟩ (.leaf (.cert 31 8)) (.leaf (.cert 32 8))) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 33 8)) (.leaf (.cert 8 9)))) (.leaf (.cert 3 9))))),
    .split .axisB ⟨45, 64⟩ (.split .axisV ⟨203, 640⟩ (.split .axisB ⟨87, 128⟩ (.split .axisR ⟨771, 800⟩ (.split .axisR ⟨307, 320⟩ (.leaf (.cert 47 8)) (.leaf (.cert 20 8))) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 24 10)) (.leaf (.cert 25 9)))) (.split .axisV ⟨377, 1280⟩ (.split .axisR ⟨771, 800⟩ (.split .axisR ⟨307, 320⟩ (.leaf (.cert 48 8)) (.leaf (.cert 26 7))) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 27 7)) (.leaf (.cert 28 8)))) (.leaf (.exclFourier 9)))) (.split .axisB ⟨87, 128⟩ (.split .axisV ⟨87, 256⟩ (.split .axisB ⟨171, 256⟩ (.split .axisV ⟨841, 2560⟩ (.split .axisR ⟨771, 800⟩ (.leaf (.cert 0 3)) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 29 8)) (.leaf (.cert 6 8)))) (.leaf (.exclFourier 11))) (.leaf (.cert 20 9))) (.leaf (.cert 12 8))) (.leaf (.cert 11 8)))) (.split .axisV ⟨203, 640⟩ (.split .axisB ⟨93, 128⟩ (.split .axisV ⟨377, 1280⟩ (.split .axisB ⟨183, 256⟩ (.split .axisV ⟨145, 512⟩ (.split .axisR ⟨771, 800⟩ (.leaf (.cert 7 8)) (.leaf (.cert 15 9))) (.leaf (.cert 59 9))) (.leaf (.cert 20 10))) (.leaf (.cert 24 11))) (.leaf (.cert 25 10))) (.leaf (.exclNonFourier))),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .split .axisR ⟨771, 800⟩ (.split .axisR ⟨307, 320⟩ (.leaf (.cert 17 10)) (.split .axisR ⟨3077, 3200⟩ (.leaf (.cert 18 8)) (.leaf (.cert 19 8)))) (.split .axisR ⟨1549, 1600⟩ (.split .axisR ⟨3091, 3200⟩ (.leaf (.cert 21 9)) (.leaf (.cert 22 9))) (.split .axisR ⟨621, 640⟩ (.leaf (.cert 23 9)) (.leaf (.cert 1 7)))),
    .split .axisB ⟨51, 64⟩ (.split .axisR ⟨771, 800⟩ (.split .axisR ⟨307, 320⟩ (.leaf (.cert 4 9)) (.leaf (.cert 13 10))) (.split .axisR ⟨1549, 1600⟩ (.split .axisR ⟨3091, 3200⟩ (.leaf (.cert 14 10)) (.leaf (.cert 15 10))) (.split .axisR ⟨621, 640⟩ (.leaf (.cert 16 9)) (.leaf (.cert 3 10))))) (.split .axisV ⟨87, 640⟩ (.split .axisR ⟨771, 800⟩ (.split .axisR ⟨307, 320⟩ (.leaf (.cert 12 9)) (.leaf (.cert 0 4))) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 11 9)) (.split .axisR ⟨621, 640⟩ (.leaf (.cert 34 10)) (.leaf (.cert 35 9))))) (.split .axisB ⟨105, 128⟩ (.split .axisV ⟨203, 1280⟩ (.split .axisR ⟨771, 800⟩ (.split .axisR ⟨307, 320⟩ (.leaf (.cert 36 9)) (.leaf (.cert 37 9))) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 38 9)) (.leaf (.cert 39 9)))) (.split .axisB ⟨207, 256⟩ (.split .axisR ⟨771, 800⟩ (.leaf (.cert 34 11)) (.leaf (.cert 40 9))) (.leaf (.cert 26 8)))) (.split .axisV ⟨203, 1280⟩ (.split .axisB ⟨213, 256⟩ (.split .axisR ⟨771, 800⟩ (.leaf (.cert 26 9)) (.leaf (.cert 35 10))) (.leaf (.cert 27 8))) (.leaf (.cert 28 9))))),
    .split .axisB ⟨51, 64⟩ (.split .axisV ⟨29, 128⟩ (.split .axisB ⟨99, 128⟩ (.split .axisR ⟨771, 800⟩ (.split .axisR ⟨307, 320⟩ (.leaf (.cert 41 9)) (.leaf (.cert 42 9))) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 43 10)) (.leaf (.cert 44 10)))) (.split .axisV ⟨261, 1280⟩ (.split .axisB ⟨201, 256⟩ (.split .axisR ⟨771, 800⟩ (.split .axisR ⟨307, 320⟩ (.leaf (.cert 45 9)) (.leaf (.cert 46 9))) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 47 9)) (.leaf (.cert 48 9)))) (.leaf (.cert 49 8))) (.leaf (.cert 29 9)))) (.leaf (.cert 6 9))) (.leaf (.cert 7 9)),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .split .axisB ⟨57, 64⟩ (.split .axisR ⟨771, 800⟩ (.split .axisR ⟨307, 320⟩ (.split .axisR ⟨3063, 3200⟩ (.leaf (.cert 49 9)) (.leaf (.cert 50 8))) (.split .axisR ⟨3077, 3200⟩ (.leaf (.cert 51 8)) (.leaf (.cert 52 8)))) (.split .axisR ⟨1549, 1600⟩ (.split .axisR ⟨3091, 3200⟩ (.leaf (.cert 53 8)) (.leaf (.cert 26 10))) (.split .axisR ⟨621, 640⟩ (.leaf (.cert 30 9)) (.leaf (.cert 54 11))))) (.split .axisV ⟨29, 640⟩ (.split .axisB ⟨117, 128⟩ (.split .axisR ⟨771, 800⟩ (.split .axisR ⟨307, 320⟩ (.split .axisR ⟨3063, 3200⟩ (.leaf (.cert 55 11)) (.leaf (.cert 16 10))) (.split .axisR ⟨3077, 3200⟩ (.leaf (.cert 50 9)) (.leaf (.cert 6 10)))) (.split .axisR ⟨1549, 1600⟩ (.split .axisR ⟨3091, 3200⟩ (.leaf (.cert 56 10)) (.leaf (.cert 57 10))) (.split .axisR ⟨621, 640⟩ (.leaf (.cert 58 10)) (.leaf (.cert 59 10))))) (.split .axisV ⟨29, 1280⟩ (.split .axisR ⟨771, 800⟩ (.split .axisR ⟨307, 320⟩ (.split .axisR ⟨3063, 3200⟩ (.leaf (.cert 60 9)) (.leaf (.cert 61 9))) (.split .axisR ⟨3077, 3200⟩ (.leaf (.cert 35 11)) (.leaf (.cert 18 9)))) (.split .axisR ⟨1549, 1600⟩ (.split .axisR ⟨3091, 3200⟩ (.leaf (.cert 14 11)) (.split .axisR ⟨6189, 6400⟩ (.leaf (.cert 36 10)) (.leaf (.cert 51 9)))) (.split .axisR ⟨621, 640⟩ (.split .axisR ⟨6203, 6400⟩ (.leaf (.cert 52 9)) (.leaf (.cert 36 11))) (.split .axisR ⟨6217, 6400⟩ (.leaf (.cert 17 11)) (.leaf (.cert 13 11)))))) (.split .axisB ⟨237, 256⟩ (.split .axisR ⟨771, 800⟩ (.split .axisR ⟨307, 320⟩ (.split .axisR ⟨3063, 3200⟩ (.leaf (.cert 53 9)) (.leaf (.cert 14 12))) (.split .axisR ⟨3077, 3200⟩ (.leaf (.cert 62 9)) (.leaf (.cert 63 9)))) (.split .axisR ⟨1549, 1600⟩ (.split .axisR ⟨3091, 3200⟩ (.leaf (.cert 43 11)) (.leaf (.cert 15 11))) (.split .axisR ⟨621, 640⟩ (.leaf (.cert 25 11)) (.leaf (.cert 10 7))))) (.split .axisV ⟨87, 2560⟩ (.split .axisR ⟨771, 800⟩ (.split .axisR ⟨307, 320⟩ (.split .axisR ⟨3063, 3200⟩ (.leaf (.cert 56 11)) (.leaf (.cert 57 11))) (.split .axisR ⟨3077, 3200⟩ (.leaf (.cert 58 11)) (.leaf (.cert 59 11)))) (.split .axisR ⟨1549, 1600⟩ (.split .axisR ⟨3091, 3200⟩ (.leaf (.cert 60 10)) (.leaf (.cert 61 10))) (.split .axisR ⟨621, 640⟩ (.leaf (.cert 27 9)) (.split .axisR ⟨6217, 6400⟩ (.leaf (.cert 62 10)) (.leaf (.cert 63 10)))))) (.split .axisR ⟨771, 800⟩ (.split .axisR ⟨307, 320⟩ (.split .axisR ⟨3063, 3200⟩ (.leaf (.cert 2 9)) (.leaf (.cert 16 11))) (.split .axisR ⟨3077, 3200⟩ (.leaf (.cert 12 10)) (.leaf (.cert 5 7)))) (.split .axisR ⟨1549, 1600⟩ (.split .axisR ⟨3091, 3200⟩ (.leaf (.cert 9 9)) (.leaf (.cert 37 10))) (.split .axisR ⟨621, 640⟩ (.leaf (.cert 38 10)) (.leaf (.cert 39 10))))))))) (.split .axisB ⟨117, 128⟩ (.split .axisV ⟨87, 1280⟩ (.split .axisR ⟨771, 800⟩ (.split .axisR ⟨307, 320⟩ (.split .axisR ⟨3063, 3200⟩ (.leaf (.cert 10 8)) (.leaf (.cert 30 10))) (.split .axisR ⟨3077, 3200⟩ (.leaf (.cert 40 10)) (.leaf (.cert 34 12)))) (.split .axisR ⟨1549, 1600⟩ (.split .axisR ⟨3091, 3200⟩ (.leaf (.cert 35 12)) (.leaf (.cert 36 12))) (.split .axisR ⟨621, 640⟩ (.leaf (.cert 44 11)) (.leaf (.cert 31 9))))) (.split .axisB ⟨231, 256⟩ (.split .axisR ⟨771, 800⟩ (.split .axisR ⟨307, 320⟩ (.leaf (.cert 41 10)) (.leaf (.cert 42 10))) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 14 13)) (.leaf (.cert 15 12)))) (.split .axisV ⟨203, 2560⟩ (.leaf (.cert 27 10)) (.leaf (.cert 16 12))))) (.split .axisV ⟨87, 1280⟩ (.split .axisB ⟨237, 256⟩ (.split .axisV ⟨29, 512⟩ (.split .axisR ⟨771, 800⟩ (.split .axisR ⟨307, 320⟩ (.leaf (.cert 17 12)) (.leaf (.cert 18 10))) (.split .axisR ⟨1549, 1600⟩ (.split .axisR ⟨3091, 3200⟩ (.leaf (.cert 32 9)) (.leaf (.cert 33 9))) (.split .axisR ⟨621, 640⟩ (.leaf (.cert 8 10)) (.leaf (.cert 20 11))))) (.split .axisR ⟨771, 800⟩ (.leaf (.cert 19 9)) (.leaf (.cert 21 10)))) (.split .axisV ⟨29, 512⟩ (.split .axisR ⟨771, 800⟩ (.leaf (.cert 22 10)) (.leaf (.cert 24 12))) (.leaf (.exclNonFourier)))) (.leaf (.cert 23 10))))),
    .split .axisB ⟨57, 64⟩ (.split .axisV ⟨87, 640⟩ (.split .axisB ⟨111, 128⟩ (.split .axisV ⟨29, 256⟩ (.split .axisR ⟨771, 800⟩ (.split .axisR ⟨307, 320⟩ (.leaf (.cert 25 12)) (.leaf (.cert 26 11))) (.split .axisR ⟨1549, 1600⟩ (.leaf (.cert 27 11)) (.leaf (.cert 6 11)))) (.split .axisB ⟨219, 256⟩ (.split .axisR ⟨771, 800⟩ (.leaf (.cert 1 8)) (.leaf (.cert 18 11))) (.leaf (.cert 3 11)))) (.split .axisV ⟨29, 256⟩ (.split .axisB ⟨225, 256⟩ (.split .axisR ⟨771, 800⟩ (.leaf (.cert 4 10)) (.leaf (.cert 12 11))) (.leaf (.cert 13 12))) (.leaf (.cert 0 5)))) (.leaf (.cert 11 10))) (.leaf (.cert 34 13)),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier)
  ]
}

set_option maxHeartbeats 1000000 in
theorem slab1_ok :
    checkRootGrid3D (checkExtLeaf true true highRhoFourierExcls highRhoLeafShards) slab1Box slab1Grid = true := by
  decide +kernel

def slab2Box : Box3D := ⟨⟨389, 400⟩, ⟨99, 100⟩, ⟨0, 1⟩, ⟨15, 16⟩, ⟨0, 1⟩, ⟨29, 32⟩⟩
def slab2Grid : RootGrid3D ExtLeaf :=
{
  rPart := [⟨389, 400⟩, ⟨99, 100⟩]
  bPart := bPartHR
  vPart := vPartHR
  trees := [
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 28 10)) (.leaf (.cert 29 10))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.leaf (.cert 6 12)) (.leaf (.cert 7 10))) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 17 13)) (.leaf (.cert 18 12)))),
    .split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 19 10)) (.leaf (.cert 21 11))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.leaf (.cert 22 11)) (.leaf (.cert 23 11))) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 1 9)) (.leaf (.cert 4 11)))),
    .split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 13 13)) (.split .axisR ⟨3133, 3200⟩ (.leaf (.cert 14 14)) (.leaf (.cert 15 13)))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.leaf (.cert 16 13)) (.leaf (.cert 3 12))) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 12 12)) (.split .axisR ⟨6329, 6400⟩ (.leaf (.cert 0 6)) (.leaf (.cert 11 11))))),
    .split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 34 14)) (.split .axisR ⟨3133, 3200⟩ (.leaf (.cert 35 13)) (.leaf (.cert 36 13)))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.leaf (.cert 37 11)) (.leaf (.cert 38 11))) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 39 11)) (.leaf (.cert 40 11)))),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 41 11)) (.leaf (.cert 42 11))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.leaf (.cert 43 12)) (.leaf (.cert 44 12))) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 45 10)) (.leaf (.cert 46 10)))),
    .split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 47 10)) (.leaf (.cert 48 10))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.leaf (.cert 49 10)) (.leaf (.cert 50 10))) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 51 10)) (.leaf (.cert 52 10)))),
    .split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 53 10)) (.split .axisR ⟨3133, 3200⟩ (.leaf (.cert 54 12)) (.leaf (.cert 55 12)))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.leaf (.cert 56 12)) (.leaf (.cert 57 12))) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 58 12)) (.split .axisR ⟨6329, 6400⟩ (.leaf (.cert 59 12)) (.leaf (.cert 60 11))))),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 61 11)) (.leaf (.cert 62 11))) (.split .axisR ⟨1577, 1600⟩ (.leaf (.cert 63 11)) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 2 10)) (.leaf (.cert 5 8)))),
    .split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 9 10)) (.leaf (.cert 10 9))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.leaf (.cert 30 11)) (.leaf (.cert 31 10))) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 32 10)) (.leaf (.cert 33 10)))),
    .split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 8 11)) (.split .axisR ⟨3133, 3200⟩ (.leaf (.cert 20 12)) (.leaf (.cert 24 13)))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.leaf (.cert 25 13)) (.leaf (.cert 26 12))) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 27 12)) (.leaf (.cert 43 13)))),
    .split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.split .axisR ⟨3119, 3200⟩ (.leaf (.cert 28 11)) (.leaf (.cert 29 11))) (.split .axisR ⟨3133, 3200⟩ (.leaf (.cert 6 13)) (.leaf (.cert 7 11)))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.leaf (.cert 17 14)) (.leaf (.cert 18 13))) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 19 11)) (.split .axisR ⟨6329, 6400⟩ (.leaf (.cert 60 12)) (.leaf (.cert 21 12))))),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 22 12)) (.leaf (.cert 23 12))) (.split .axisR ⟨1577, 1600⟩ (.leaf (.cert 1 10)) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 4 12)) (.leaf (.cert 13 14)))),
    .split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 14 15)) (.leaf (.cert 15 14))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.leaf (.cert 16 14)) (.leaf (.cert 3 13))) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 12 13)) (.leaf (.cert 0 7)))),
    .split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 11 12)) (.split .axisR ⟨3133, 3200⟩ (.leaf (.cert 34 15)) (.leaf (.cert 35 14)))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.leaf (.cert 36 14)) (.leaf (.cert 37 12))) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 38 12)) (.leaf (.cert 39 12)))),
    .split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.split .axisR ⟨3119, 3200⟩ (.leaf (.cert 40 12)) (.leaf (.cert 41 12))) (.split .axisR ⟨3133, 3200⟩ (.leaf (.cert 42 12)) (.leaf (.cert 43 14)))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.leaf (.cert 44 13)) (.leaf (.cert 45 11))) (.split .axisR ⟨3161, 3200⟩ (.split .axisR ⟨1263, 1280⟩ (.leaf (.cert 46 11)) (.leaf (.cert 47 11))) (.split .axisR ⟨6329, 6400⟩ (.leaf (.cert 48 11)) (.leaf (.cert 49 11))))),
    .split .axisB ⟨21, 64⟩ (.split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.split .axisR ⟨3119, 3200⟩ (.leaf (.cert 50 11)) (.leaf (.cert 51 11))) (.split .axisR ⟨3133, 3200⟩ (.leaf (.cert 52 11)) (.leaf (.cert 53 11)))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.leaf (.cert 54 13)) (.leaf (.cert 55 13))) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 56 13)) (.leaf (.cert 57 13))))) (.split .axisV ⟨377, 640⟩ (.split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 58 13)) (.leaf (.cert 59 13))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.leaf (.cert 60 13)) (.leaf (.cert 61 12))) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 62 12)) (.leaf (.cert 63 12))))) (.split .axisB ⟨45, 128⟩ (.split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 2 11)) (.leaf (.cert 5 9))) (.split .axisR ⟨1577, 1600⟩ (.leaf (.cert 9 11)) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 10 10)) (.leaf (.cert 30 12))))) (.split .axisV ⟨783, 1280⟩ (.leaf (.exclFourier 0)) (.leaf (.exclNonFourier))))),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 31 11)) (.leaf (.cert 32 11))) (.split .axisR ⟨1577, 1600⟩ (.leaf (.cert 33 11)) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 8 12)) (.leaf (.cert 20 13)))),
    .split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 24 14)) (.leaf (.cert 25 14))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.leaf (.cert 26 13)) (.leaf (.cert 27 13))) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 28 12)) (.leaf (.cert 29 12)))),
    .split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 6 14)) (.leaf (.cert 19 12))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.leaf (.cert 7 12)) (.leaf (.cert 17 15))) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 18 14)) (.leaf (.cert 19 13)))),
    .split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 21 13)) (.split .axisR ⟨3133, 3200⟩ (.leaf (.cert 22 13)) (.leaf (.cert 23 13)))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.leaf (.cert 1 11)) (.leaf (.cert 4 13))) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 13 15)) (.split .axisR ⟨6329, 6400⟩ (.leaf (.cert 14 16)) (.leaf (.cert 15 15))))),
    .split .axisB ⟨27, 64⟩ (.split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.split .axisR ⟨3119, 3200⟩ (.leaf (.cert 16 15)) (.leaf (.cert 3 14))) (.split .axisR ⟨3133, 3200⟩ (.leaf (.cert 12 14)) (.leaf (.cert 0 8)))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.leaf (.cert 11 13)) (.leaf (.cert 34 16))) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 44 14)) (.split .axisR ⟨6329, 6400⟩ (.leaf (.cert 35 15)) (.leaf (.cert 36 15)))))) (.split .axisV ⟨319, 640⟩ (.split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 37 13)) (.split .axisR ⟨3133, 3200⟩ (.leaf (.cert 38 13)) (.leaf (.cert 39 13)))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.leaf (.cert 40 13)) (.leaf (.cert 41 13))) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 42 13)) (.leaf (.cert 12 15))))) (.split .axisB ⟨57, 128⟩ (.split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 43 15)) (.split .axisR ⟨3133, 3200⟩ (.leaf (.cert 45 12)) (.leaf (.cert 44 15)))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.leaf (.cert 45 13)) (.leaf (.cert 46 12))) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 47 12)) (.split .axisR ⟨6329, 6400⟩ (.leaf (.cert 48 12)) (.leaf (.cert 49 12)))))) (.split .axisV ⟨667, 1280⟩ (.split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 50 12)) (.split .axisR ⟨3133, 3200⟩ (.leaf (.cert 51 12)) (.leaf (.cert 46 13)))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.leaf (.cert 52 12)) (.leaf (.cert 47 13))) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 53 12)) (.leaf (.cert 54 14))))) (.leaf (.exclFourier 1))))),
    .split .axisB ⟨27, 64⟩ (.split .axisV ⟨377, 640⟩ (.split .axisB ⟨51, 128⟩ (.split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 55 14)) (.leaf (.cert 56 14))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.leaf (.cert 57 14)) (.leaf (.cert 58 14))) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 59 14)) (.leaf (.cert 48 13))))) (.split .axisV ⟨145, 256⟩ (.split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 60 14)) (.leaf (.cert 61 13))) (.split .axisR ⟨1577, 1600⟩ (.leaf (.cert 45 14)) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 62 13)) (.leaf (.cert 37 14))))) (.leaf (.exclFourier 2)))) (.split .axisB ⟨51, 128⟩ (.split .axisV ⟨783, 1280⟩ (.leaf (.cert 35 16)) (.leaf (.exclNonFourier))) (.leaf (.cert 49 13)))) (.split .axisV ⟨377, 640⟩ (.split .axisB ⟨57, 128⟩ (.split .axisV ⟨145, 256⟩ (.leaf (.exclFourier 3)) (.leaf (.cert 50 13))) (.split .axisV ⟨145, 256⟩ (.leaf (.exclFourier 10)) (.leaf (.exclNonFourier)))) (.leaf (.exclNonFourier))),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 63 13)) (.leaf (.cert 2 12))) (.split .axisR ⟨1577, 1600⟩ (.leaf (.cert 5 10)) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 9 12)) (.leaf (.cert 10 11)))),
    .split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 30 13)) (.leaf (.cert 31 12))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.leaf (.cert 32 12)) (.leaf (.cert 33 12))) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 8 13)) (.leaf (.cert 20 14)))),
    .split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 24 15)) (.split .axisR ⟨3133, 3200⟩ (.leaf (.cert 25 15)) (.leaf (.cert 26 14)))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.leaf (.cert 27 14)) (.leaf (.cert 28 13))) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 29 13)) (.leaf (.cert 6 15)))),
    .split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 7 13)) (.split .axisR ⟨3133, 3200⟩ (.leaf (.cert 17 16)) (.leaf (.cert 18 15)))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.leaf (.cert 19 14)) (.leaf (.cert 21 14))) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 22 14)) (.leaf (.cert 23 14)))),
    .split .axisB ⟨33, 64⟩ (.split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 1 12)) (.split .axisR ⟨3133, 3200⟩ (.leaf (.cert 4 14)) (.leaf (.cert 13 16)))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.leaf (.cert 14 17)) (.leaf (.cert 15 16))) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 16 16)) (.split .axisR ⟨6329, 6400⟩ (.leaf (.cert 3 15)) (.leaf (.cert 12 16)))))) (.split .axisV ⟨261, 640⟩ (.split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 0 9)) (.leaf (.cert 11 14))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.leaf (.cert 34 17)) (.leaf (.cert 35 17))) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 36 16)) (.leaf (.cert 37 15))))) (.split .axisB ⟨69, 128⟩ (.split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 38 14)) (.leaf (.cert 39 14))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.leaf (.cert 40 14)) (.leaf (.cert 41 14))) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 42 14)) (.leaf (.cert 43 16))))) (.split .axisV ⟨551, 1280⟩ (.split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 44 16)) (.leaf (.cert 45 15))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.leaf (.cert 46 14)) (.leaf (.cert 47 14))) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 48 14)) (.leaf (.cert 49 14))))) (.split .axisB ⟨141, 256⟩ (.split .axisV ⟨1131, 2560⟩ (.split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 50 14)) (.leaf (.cert 51 13))) (.split .axisR ⟨1577, 1600⟩ (.leaf (.cert 52 13)) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 53 13)) (.leaf (.cert 54 15))))) (.split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 55 15)) (.leaf (.cert 56 15))) (.split .axisR ⟨1577, 1600⟩ (.leaf (.cert 57 15)) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 58 15)) (.leaf (.cert 59 15)))))) (.split .axisV ⟨1131, 2560⟩ (.split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 60 15)) (.leaf (.cert 61 14))) (.split .axisR ⟨1577, 1600⟩ (.leaf (.cert 62 14)) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 63 14)) (.leaf (.cert 2 13))))) (.leaf (.cert 36 17))))))),
    .split .axisB ⟨33, 64⟩ (.split .axisV ⟨319, 640⟩ (.split .axisB ⟨63, 128⟩ (.split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 5 11)) (.split .axisR ⟨3133, 3200⟩ (.leaf (.cert 9 13)) (.leaf (.cert 10 12)))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.leaf (.cert 30 14)) (.leaf (.cert 31 13))) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 32 13)) (.leaf (.cert 33 13))))) (.split .axisV ⟨609, 1280⟩ (.split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 51 14)) (.leaf (.cert 8 14))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.leaf (.cert 20 15)) (.leaf (.cert 24 16))) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 25 16)) (.leaf (.cert 26 15))))) (.split .axisB ⟨129, 256⟩ (.split .axisV ⟨1247, 2560⟩ (.split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 52 14)) (.leaf (.cert 27 15))) (.split .axisR ⟨1577, 1600⟩ (.leaf (.cert 28 14)) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 29 14)) (.leaf (.cert 6 16))))) (.split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 57 16)) (.leaf (.cert 7 14))) (.split .axisR ⟨1577, 1600⟩ (.leaf (.cert 17 17)) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 18 16)) (.leaf (.cert 19 15)))))) (.split .axisV ⟨1247, 2560⟩ (.split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 21 15)) (.leaf (.cert 22 15))) (.split .axisR ⟨1577, 1600⟩ (.leaf (.cert 23 15)) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 1 13)) (.leaf (.cert 4 15))))) (.split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 46 15)) (.leaf (.cert 58 16))) (.split .axisR ⟨1577, 1600⟩ (.leaf (.cert 12 17)) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 13 17)) (.leaf (.cert 14 18))))))))) (.split .axisB ⟨63, 128⟩ (.split .axisV ⟨667, 1280⟩ (.split .axisB ⟨123, 256⟩ (.split .axisV ⟨261, 512⟩ (.split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 61 15)) (.leaf (.cert 15 17))) (.split .axisR ⟨1577, 1600⟩ (.leaf (.cert 16 17)) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 3 16)) (.leaf (.cert 12 18))))) (.leaf (.exclFourier 4))) (.split .axisV ⟨261, 512⟩ (.split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 62 15)) (.leaf (.cert 0 10))) (.split .axisR ⟨1577, 1600⟩ (.leaf (.cert 11 15)) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 34 18)) (.leaf (.cert 35 18))))) (.leaf (.exclFourier 5)))) (.leaf (.exclFourier 6))) (.split .axisV ⟨667, 1280⟩ (.split .axisB ⟨129, 256⟩ (.split .axisV ⟨261, 512⟩ (.split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 37 16)) (.leaf (.cert 36 18))) (.split .axisR ⟨1577, 1600⟩ (.leaf (.cert 37 17)) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 38 15)) (.leaf (.cert 39 15))))) (.leaf (.exclNonFourier))) (.leaf (.exclNonFourier))) (.leaf (.exclNonFourier))))) (.split .axisV ⟨319, 640⟩ (.split .axisB ⟨69, 128⟩ (.split .axisV ⟨609, 1280⟩ (.split .axisB ⟨135, 256⟩ (.split .axisV ⟨1189, 2560⟩ (.split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 40 15)) (.leaf (.cert 41 15))) (.split .axisR ⟨1577, 1600⟩ (.leaf (.cert 42 15)) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 43 17)) (.leaf (.cert 44 17))))) (.split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 45 16)) (.leaf (.cert 46 16))) (.split .axisR ⟨1577, 1600⟩ (.leaf (.cert 38 16)) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 47 15)) (.leaf (.cert 48 15)))))) (.split .axisV ⟨1189, 2560⟩ (.split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 49 15)) (.leaf (.cert 50 15))) (.split .axisR ⟨1577, 1600⟩ (.leaf (.cert 51 15)) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 52 15)) (.leaf (.cert 53 14))))) (.split .axisR ⟨157, 160⟩ (.leaf (.cert 37 18)) (.split .axisR ⟨1577, 1600⟩ (.leaf (.cert 38 17)) (.leaf (.cert 39 16)))))) (.split .axisB ⟨135, 256⟩ (.split .axisV ⟨1247, 2560⟩ (.split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 47 16)) (.leaf (.cert 59 16))) (.split .axisR ⟨1577, 1600⟩ (.leaf (.cert 54 16)) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 55 16)) (.leaf (.cert 56 16))))) (.leaf (.exclNonFourier))) (.leaf (.exclNonFourier)))) (.split .axisV ⟨609, 1280⟩ (.leaf (.cert 40 16)) (.leaf (.exclNonFourier)))) (.leaf (.exclNonFourier))),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 57 17)) (.leaf (.cert 58 17))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.leaf (.cert 59 17)) (.leaf (.cert 60 16))) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 61 16)) (.leaf (.cert 62 16)))),
    .split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 63 15)) (.split .axisR ⟨3133, 3200⟩ (.leaf (.cert 2 14)) (.leaf (.cert 5 12)))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.leaf (.cert 9 14)) (.leaf (.cert 10 13))) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 30 15)) (.leaf (.cert 31 14)))),
    .split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 32 14)) (.split .axisR ⟨3133, 3200⟩ (.leaf (.cert 33 14)) (.leaf (.cert 8 15)))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.leaf (.cert 20 16)) (.leaf (.cert 24 17))) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 25 17)) (.split .axisR ⟨6329, 6400⟩ (.leaf (.cert 26 16)) (.leaf (.cert 27 16))))),
    .split .axisB ⟨39, 64⟩ (.split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 28 15)) (.split .axisR ⟨3133, 3200⟩ (.leaf (.cert 29 15)) (.leaf (.cert 6 17)))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.leaf (.cert 7 15)) (.leaf (.cert 17 18))) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 18 17)) (.leaf (.cert 19 16))))) (.split .axisV ⟨203, 640⟩ (.split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 21 16)) (.split .axisR ⟨3133, 3200⟩ (.leaf (.cert 22 16)) (.leaf (.cert 23 16)))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.leaf (.cert 1 14)) (.leaf (.cert 4 16))) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 13 18)) (.leaf (.cert 14 19))))) (.split .axisB ⟨81, 128⟩ (.split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 15 18)) (.leaf (.cert 16 18))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.leaf (.cert 3 17)) (.leaf (.cert 12 19))) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 0 11)) (.leaf (.cert 11 16))))) (.split .axisV ⟨87, 256⟩ (.split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 34 19)) (.leaf (.cert 35 19))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.leaf (.cert 36 19)) (.leaf (.cert 37 19))) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 38 18)) (.leaf (.cert 39 17))))) (.split .axisB ⟨165, 256⟩ (.leaf (.cert 41 16)) (.leaf (.exclFourier 7)))))),
    .split .axisB ⟨39, 64⟩ (.split .axisV ⟨261, 640⟩ (.split .axisB ⟨75, 128⟩ (.split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 40 17)) (.leaf (.cert 41 17))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.leaf (.cert 42 16)) (.leaf (.cert 43 18))) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 44 18)) (.leaf (.cert 45 17))))) (.split .axisV ⟨493, 1280⟩ (.split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 46 17)) (.leaf (.cert 47 17))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.leaf (.cert 48 16)) (.leaf (.cert 49 16))) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 50 16)) (.leaf (.cert 51 16))))) (.split .axisB ⟨153, 256⟩ (.split .axisV ⟨203, 512⟩ (.split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 52 16)) (.leaf (.cert 53 15))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.leaf (.cert 54 17)) (.leaf (.cert 55 17))) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 56 17)) (.leaf (.cert 57 18))))) (.leaf (.cert 42 17))) (.leaf (.cert 43 19))))) (.split .axisB ⟨75, 128⟩ (.split .axisV ⟨551, 1280⟩ (.split .axisB ⟨147, 256⟩ (.split .axisV ⟨1073, 2560⟩ (.split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 58 18)) (.leaf (.cert 59 18))) (.split .axisR ⟨1577, 1600⟩ (.leaf (.cert 60 17)) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 61 17)) (.leaf (.cert 62 17))))) (.split .axisR ⟨157, 160⟩ (.leaf (.cert 44 19)) (.split .axisR ⟨1577, 1600⟩ (.leaf (.cert 45 18)) (.leaf (.cert 46 18))))) (.leaf (.cert 47 18))) (.split .axisB ⟨147, 256⟩ (.leaf (.cert 48 17)) (.leaf (.exclNonFourier)))) (.split .axisV ⟨551, 1280⟩ (.split .axisB ⟨153, 256⟩ (.split .axisV ⟨1073, 2560⟩ (.leaf (.cert 49 17)) (.leaf (.exclNonFourier))) (.leaf (.exclNonFourier))) (.leaf (.exclNonFourier))))) (.split .axisV ⟨261, 640⟩ (.split .axisB ⟨81, 128⟩ (.split .axisV ⟨493, 1280⟩ (.split .axisB ⟨159, 256⟩ (.split .axisV ⟨957, 2560⟩ (.leaf (.cert 50 17)) (.leaf (.cert 51 17))) (.split .axisV ⟨957, 2560⟩ (.split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 63 16)) (.leaf (.cert 2 15))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.leaf (.cert 5 13)) (.leaf (.cert 9 15))) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 10 14)) (.leaf (.cert 30 16))))) (.leaf (.exclFourier 12)))) (.leaf (.exclFourier 8))) (.split .axisV ⟨493, 1280⟩ (.leaf (.cert 60 18)) (.leaf (.exclNonFourier)))) (.leaf (.exclNonFourier))),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.split .axisR ⟨3119, 3200⟩ (.leaf (.cert 31 15)) (.leaf (.cert 32 15))) (.split .axisR ⟨3133, 3200⟩ (.leaf (.cert 33 15)) (.leaf (.cert 8 16)))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.leaf (.cert 20 17)) (.leaf (.cert 24 18))) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 25 18)) (.split .axisR ⟨6329, 6400⟩ (.leaf (.cert 26 17)) (.leaf (.cert 27 17))))),
    .split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.split .axisR ⟨3119, 3200⟩ (.leaf (.cert 28 16)) (.leaf (.cert 29 16))) (.split .axisR ⟨3133, 3200⟩ (.leaf (.cert 6 18)) (.leaf (.cert 7 16)))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.leaf (.cert 17 19)) (.leaf (.cert 18 18))) (.split .axisR ⟨3161, 3200⟩ (.split .axisR ⟨1263, 1280⟩ (.leaf (.cert 19 17)) (.leaf (.cert 21 17))) (.split .axisR ⟨6329, 6400⟩ (.leaf (.cert 22 17)) (.leaf (.cert 23 17))))),
    .split .axisB ⟨45, 64⟩ (.split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 1 15)) (.split .axisR ⟨3133, 3200⟩ (.leaf (.cert 4 17)) (.leaf (.cert 13 19)))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.leaf (.cert 14 20)) (.leaf (.cert 15 19))) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 16 19)) (.split .axisR ⟨6329, 6400⟩ (.leaf (.cert 3 18)) (.leaf (.cert 12 20)))))) (.split .axisV ⟨29, 128⟩ (.split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 0 12)) (.split .axisR ⟨3133, 3200⟩ (.leaf (.cert 11 17)) (.leaf (.cert 34 20)))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.leaf (.cert 35 20)) (.leaf (.cert 36 20))) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 53 16)) (.split .axisR ⟨6329, 6400⟩ (.leaf (.cert 37 20)) (.leaf (.cert 38 19)))))) (.split .axisB ⟨93, 128⟩ (.split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 39 18)) (.split .axisR ⟨3133, 3200⟩ (.leaf (.cert 40 18)) (.leaf (.cert 41 18)))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.leaf (.cert 42 18)) (.leaf (.cert 43 20))) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 44 20)) (.leaf (.cert 54 18))))) (.split .axisV ⟨319, 1280⟩ (.split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 45 19)) (.split .axisR ⟨3133, 3200⟩ (.leaf (.cert 46 19)) (.leaf (.cert 47 19)))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.leaf (.cert 48 18)) (.leaf (.cert 49 18))) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 50 18)) (.leaf (.cert 51 18))))) (.split .axisB ⟨189, 256⟩ (.split .axisV ⟨667, 2560⟩ (.leaf (.cert 61 18)) (.leaf (.cert 52 17))) (.leaf (.cert 53 17)))))),
    .split .axisB ⟨45, 64⟩ (.split .axisV ⟨203, 640⟩ (.split .axisB ⟨87, 128⟩ (.split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 52 18)) (.split .axisR ⟨3133, 3200⟩ (.leaf (.cert 53 18)) (.leaf (.cert 54 19)))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.leaf (.cert 55 18)) (.leaf (.cert 56 18))) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 57 19)) (.leaf (.cert 58 19))))) (.split .axisV ⟨377, 1280⟩ (.split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 59 19)) (.leaf (.cert 60 19))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.leaf (.cert 61 19)) (.leaf (.cert 62 18))) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 63 17)) (.leaf (.cert 2 16))))) (.leaf (.exclFourier 9)))) (.split .axisB ⟨87, 128⟩ (.split .axisV ⟨87, 256⟩ (.split .axisB ⟨171, 256⟩ (.split .axisV ⟨841, 2560⟩ (.split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 5 14)) (.leaf (.cert 9 16))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.leaf (.cert 10 15)) (.leaf (.cert 30 17))) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 31 16)) (.leaf (.cert 32 16))))) (.leaf (.exclFourier 11))) (.leaf (.exclFourier 13))) (.leaf (.cert 55 19))) (.split .axisV ⟨87, 256⟩ (.leaf (.cert 39 19)) (.leaf (.exclNonFourier))))) (.split .axisV ⟨203, 640⟩ (.split .axisB ⟨93, 128⟩ (.split .axisV ⟨377, 1280⟩ (.split .axisB ⟨183, 256⟩ (.split .axisV ⟨145, 512⟩ (.split .axisR ⟨157, 160⟩ (.leaf (.cert 63 18)) (.leaf (.cert 5 15))) (.leaf (.cert 56 19))) (.leaf (.cert 19 18))) (.leaf (.cert 54 20))) (.leaf (.cert 55 20))) (.leaf (.exclNonFourier))),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.split .axisR ⟨3119, 3200⟩ (.leaf (.cert 33 16)) (.leaf (.cert 8 17))) (.split .axisR ⟨3133, 3200⟩ (.leaf (.cert 20 18)) (.leaf (.cert 24 19)))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.split .axisR ⟨6287, 6400⟩ (.leaf (.cert 25 19)) (.leaf (.cert 26 18))) (.split .axisR ⟨6301, 6400⟩ (.leaf (.cert 27 18)) (.leaf (.cert 57 20)))) (.split .axisR ⟨3161, 3200⟩ (.split .axisR ⟨1263, 1280⟩ (.leaf (.cert 62 19)) (.leaf (.cert 58 20))) (.split .axisR ⟨6329, 6400⟩ (.leaf (.cert 28 17)) (.leaf (.cert 29 17))))),
    .split .axisB ⟨51, 64⟩ (.split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.split .axisR ⟨3119, 3200⟩ (.leaf (.cert 6 19)) (.leaf (.cert 7 17))) (.split .axisR ⟨3133, 3200⟩ (.leaf (.cert 17 20)) (.leaf (.cert 63 19)))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.leaf (.cert 18 19)) (.leaf (.cert 59 20))) (.split .axisR ⟨3161, 3200⟩ (.split .axisR ⟨1263, 1280⟩ (.leaf (.cert 19 19)) (.leaf (.cert 21 18))) (.split .axisR ⟨6329, 6400⟩ (.leaf (.cert 22 18)) (.leaf (.cert 23 18)))))) (.split .axisV ⟨87, 640⟩ (.split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.split .axisR ⟨3119, 3200⟩ (.leaf (.cert 1 16)) (.leaf (.cert 4 18))) (.split .axisR ⟨3133, 3200⟩ (.leaf (.cert 60 20)) (.leaf (.cert 5 16)))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.leaf (.cert 45 20)) (.split .axisR ⟨6301, 6400⟩ (.leaf (.cert 13 20)) (.leaf (.cert 14 21)))) (.split .axisR ⟨3161, 3200⟩ (.split .axisR ⟨1263, 1280⟩ (.leaf (.cert 15 20)) (.leaf (.cert 40 19))) (.split .axisR ⟨6329, 6400⟩ (.leaf (.cert 10 16)) (.leaf (.cert 9 17)))))) (.split .axisB ⟨105, 128⟩ (.split .axisV ⟨203, 1280⟩ (.split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 61 20)) (.split .axisR ⟨3133, 3200⟩ (.leaf (.cert 16 20)) (.leaf (.cert 3 19)))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.leaf (.cert 12 21)) (.leaf (.cert 0 13))) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 11 18)) (.split .axisR ⟨6329, 6400⟩ (.leaf (.cert 34 21)) (.leaf (.cert 35 21)))))) (.split .axisB ⟨207, 256⟩ (.split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 56 20)) (.leaf (.cert 57 21))) (.split .axisR ⟨1577, 1600⟩ (.leaf (.cert 62 20)) (.leaf (.cert 63 20)))) (.leaf (.cert 58 21)))) (.split .axisV ⟨203, 1280⟩ (.split .axisB ⟨213, 256⟩ (.split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 59 21)) (.leaf (.cert 60 21))) (.split .axisR ⟨1577, 1600⟩ (.leaf (.cert 61 21)) (.leaf (.cert 62 21)))) (.leaf (.cert 63 21))) (.leaf (.cert 2 17))))),
    .split .axisB ⟨51, 64⟩ (.split .axisV ⟨29, 128⟩ (.split .axisB ⟨99, 128⟩ (.split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 36 21)) (.split .axisR ⟨3133, 3200⟩ (.leaf (.cert 37 21)) (.leaf (.cert 38 20)))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.leaf (.cert 39 20)) (.leaf (.cert 40 20))) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 41 19)) (.split .axisR ⟨6329, 6400⟩ (.leaf (.cert 42 19)) (.leaf (.cert 43 21)))))) (.split .axisV ⟨261, 1280⟩ (.split .axisB ⟨201, 256⟩ (.split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 44 21)) (.split .axisR ⟨3133, 3200⟩ (.leaf (.cert 45 21)) (.leaf (.cert 46 20)))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.leaf (.cert 47 20)) (.leaf (.cert 48 19))) (.split .axisR ⟨3161, 3200⟩ (.leaf (.cert 49 19)) (.leaf (.cert 50 19))))) (.split .axisV ⟨493, 2560⟩ (.split .axisR ⟨157, 160⟩ (.leaf (.cert 5 17)) (.leaf (.cert 9 18))) (.leaf (.cert 10 17)))) (.leaf (.cert 30 18)))) (.leaf (.cert 2 18))) (.leaf (.cert 31 17)),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .split .axisB ⟨57, 64⟩ (.split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.split .axisR ⟨3119, 3200⟩ (.leaf (.cert 51 19)) (.leaf (.cert 15 21))) (.split .axisR ⟨3133, 3200⟩ (.split .axisR ⟨6259, 6400⟩ (.leaf (.cert 52 19)) (.leaf (.cert 53 19))) (.split .axisR ⟨6273, 6400⟩ (.leaf (.cert 46 21)) (.leaf (.cert 47 21))))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.split .axisR ⟨6287, 6400⟩ (.leaf (.cert 48 20)) (.leaf (.cert 9 19))) (.split .axisR ⟨6301, 6400⟩ (.leaf (.cert 10 18)) (.leaf (.cert 10 19)))) (.split .axisR ⟨3161, 3200⟩ (.split .axisR ⟨1263, 1280⟩ (.leaf (.cert 54 21)) (.leaf (.cert 55 21))) (.split .axisR ⟨6329, 6400⟩ (.split .axisR ⟨12651, 12800⟩ (.leaf (.cert 11 19)) (.leaf (.cert 5 18))) (.split .axisR ⟨2533, 2560⟩ (.leaf (.cert 9 20)) (.leaf (.cert 49 20))))))) (.split .axisV ⟨29, 640⟩ (.split .axisB ⟨117, 128⟩ (.split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.split .axisR ⟨3119, 3200⟩ (.split .axisR ⟨6231, 6400⟩ (.leaf (.cert 56 21)) (.leaf (.cert 57 22))) (.split .axisR ⟨1249, 1280⟩ (.leaf (.cert 10 20)) (.leaf (.cert 41 20)))) (.split .axisR ⟨3133, 3200⟩ (.split .axisR ⟨6259, 6400⟩ (.leaf (.cert 42 20)) (.leaf (.cert 30 19))) (.split .axisR ⟨6273, 6400⟩ (.leaf (.cert 31 18)) (.leaf (.cert 32 17))))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.split .axisR ⟨6287, 6400⟩ (.leaf (.cert 33 17)) (.leaf (.cert 48 21))) (.split .axisR ⟨6301, 6400⟩ (.leaf (.cert 38 21)) (.leaf (.cert 39 21)))) (.split .axisR ⟨3161, 3200⟩ (.split .axisR ⟨1263, 1280⟩ (.leaf (.cert 31 19)) (.split .axisR ⟨12637, 12800⟩ (.leaf (.cert 11 20)) (.leaf (.cert 50 20)))) (.split .axisR ⟨6329, 6400⟩ (.split .axisR ⟨12651, 12800⟩ (.leaf (.cert 51 20)) (.leaf (.cert 32 18))) (.split .axisR ⟨2533, 2560⟩ (.leaf (.cert 52 20)) (.leaf (.cert 53 20))))))) (.split .axisV ⟨29, 1280⟩ (.split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.split .axisR ⟨3119, 3200⟩ (.split .axisR ⟨6231, 6400⟩ (.leaf (.cert 43 22)) (.leaf (.cert 44 22))) (.split .axisR ⟨1249, 1280⟩ (.leaf (.cert 45 22)) (.leaf (.cert 49 21)))) (.split .axisR ⟨3133, 3200⟩ (.split .axisR ⟨6259, 6400⟩ (.leaf (.cert 50 21)) (.leaf (.cert 51 21))) (.split .axisR ⟨6273, 6400⟩ (.leaf (.cert 52 21)) (.leaf (.cert 28 18))))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.split .axisR ⟨6287, 6400⟩ (.leaf (.cert 20 19)) (.leaf (.cert 11 21))) (.split .axisR ⟨6301, 6400⟩ (.split .axisR ⟨2519, 2560⟩ (.leaf (.cert 53 21)) (.leaf (.cert 34 22))) (.split .axisR ⟨12609, 12800⟩ (.leaf (.cert 35 22)) (.leaf (.cert 36 22))))) (.split .axisR ⟨3161, 3200⟩ (.split .axisR ⟨1263, 1280⟩ (.split .axisR ⟨12623, 12800⟩ (.leaf (.cert 37 22)) (.leaf (.cert 38 22))) (.split .axisR ⟨12637, 12800⟩ (.leaf (.cert 39 22)) (.leaf (.cert 40 21)))) (.split .axisR ⟨6329, 6400⟩ (.split .axisR ⟨12651, 12800⟩ (.leaf (.cert 40 22)) (.leaf (.cert 41 21))) (.split .axisR ⟨2533, 2560⟩ (.leaf (.cert 42 21)) (.leaf (.cert 33 18))))))) (.split .axisB ⟨237, 256⟩ (.split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.split .axisR ⟨3119, 3200⟩ (.split .axisR ⟨6231, 6400⟩ (.leaf (.cert 8 18)) (.leaf (.cert 26 19))) (.split .axisR ⟨1249, 1280⟩ (.leaf (.cert 46 22)) (.leaf (.cert 41 22)))) (.split .axisR ⟨3133, 3200⟩ (.split .axisR ⟨6259, 6400⟩ (.leaf (.cert 42 22)) (.leaf (.cert 47 22))) (.split .axisR ⟨6273, 6400⟩ (.leaf (.cert 48 22)) (.leaf (.cert 49 22))))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.split .axisR ⟨6287, 6400⟩ (.leaf (.cert 50 22)) (.leaf (.cert 30 20))) (.split .axisR ⟨6301, 6400⟩ (.leaf (.cert 29 18)) (.leaf (.cert 16 21)))) (.split .axisR ⟨3161, 3200⟩ (.split .axisR ⟨1263, 1280⟩ (.leaf (.cert 5 19)) (.split .axisR ⟨12637, 12800⟩ (.leaf (.cert 31 20)) (.leaf (.cert 32 19)))) (.split .axisR ⟨6329, 6400⟩ (.split .axisR ⟨12651, 12800⟩ (.leaf (.cert 33 19)) (.leaf (.cert 26 20))) (.split .axisR ⟨2533, 2560⟩ (.leaf (.cert 27 19)) (.leaf (.cert 28 19))))))) (.split .axisV ⟨87, 2560⟩ (.split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.split .axisR ⟨3119, 3200⟩ (.split .axisR ⟨6231, 6400⟩ (.leaf (.cert 58 22)) (.leaf (.cert 59 22))) (.split .axisR ⟨1249, 1280⟩ (.leaf (.cert 60 22)) (.leaf (.cert 61 22)))) (.split .axisR ⟨3133, 3200⟩ (.split .axisR ⟨6259, 6400⟩ (.leaf (.cert 62 22)) (.leaf (.cert 63 22))) (.split .axisR ⟨6273, 6400⟩ (.leaf (.cert 2 19)) (.leaf (.cert 51 22))))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.split .axisR ⟨6287, 6400⟩ (.leaf (.cert 54 22)) (.leaf (.cert 21 19))) (.split .axisR ⟨6301, 6400⟩ (.leaf (.cert 22 19)) (.leaf (.cert 7 18)))) (.split .axisR ⟨3161, 3200⟩ (.split .axisR ⟨1263, 1280⟩ (.split .axisR ⟨12623, 12800⟩ (.leaf (.cert 52 22)) (.leaf (.cert 29 19))) (.split .axisR ⟨12637, 12800⟩ (.leaf (.cert 23 19)) (.leaf (.cert 24 20)))) (.split .axisR ⟨6329, 6400⟩ (.split .axisR ⟨12651, 12800⟩ (.leaf (.cert 25 20)) (.leaf (.cert 18 20))) (.split .axisR ⟨2533, 2560⟩ (.leaf (.cert 19 20)) (.leaf (.cert 20 20))))))) (.split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.split .axisR ⟨3119, 3200⟩ (.leaf (.cert 30 21)) (.leaf (.cert 31 21))) (.split .axisR ⟨3133, 3200⟩ (.split .axisR ⟨6259, 6400⟩ (.leaf (.cert 55 22)) (.leaf (.cert 5 20))) (.split .axisR ⟨6273, 6400⟩ (.leaf (.cert 9 21)) (.leaf (.cert 10 21))))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.split .axisR ⟨6287, 6400⟩ (.leaf (.cert 32 20)) (.leaf (.cert 30 22))) (.split .axisR ⟨6301, 6400⟩ (.leaf (.cert 33 20)) (.leaf (.cert 8 19)))) (.split .axisR ⟨3161, 3200⟩ (.split .axisR ⟨1263, 1280⟩ (.leaf (.cert 28 20)) (.leaf (.cert 29 20))) (.split .axisR ⟨6329, 6400⟩ (.leaf (.cert 7 19)) (.leaf (.cert 27 20)))))))))) (.split .axisB ⟨117, 128⟩ (.split .axisV ⟨87, 1280⟩ (.split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.split .axisR ⟨3119, 3200⟩ (.leaf (.cert 31 22)) (.leaf (.cert 32 21))) (.split .axisR ⟨3133, 3200⟩ (.leaf (.cert 33 21)) (.split .axisR ⟨6273, 6400⟩ (.leaf (.cert 56 22)) (.leaf (.cert 21 20))))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.split .axisR ⟨6287, 6400⟩ (.leaf (.cert 8 20)) (.leaf (.cert 20 21))) (.split .axisR ⟨6301, 6400⟩ (.leaf (.cert 24 21)) (.leaf (.cert 25 21)))) (.split .axisR ⟨3161, 3200⟩ (.split .axisR ⟨1263, 1280⟩ (.leaf (.cert 26 21)) (.leaf (.cert 27 21))) (.split .axisR ⟨6329, 6400⟩ (.leaf (.cert 28 21)) (.leaf (.cert 29 21)))))) (.split .axisB ⟨231, 256⟩ (.split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 32 22)) (.leaf (.cert 33 22))) (.split .axisR ⟨1577, 1600⟩ (.leaf (.cert 8 21)) (.leaf (.cert 6 20)))) (.split .axisV ⟨203, 2560⟩ (.split .axisR ⟨157, 160⟩ (.leaf (.cert 20 22)) (.leaf (.cert 24 22))) (.leaf (.cert 25 22))))) (.split .axisV ⟨87, 1280⟩ (.split .axisB ⟨237, 256⟩ (.split .axisV ⟨29, 512⟩ (.split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.split .axisR ⟨3119, 3200⟩ (.leaf (.cert 22 20)) (.leaf (.cert 26 22))) (.split .axisR ⟨3133, 3200⟩ (.leaf (.cert 27 22)) (.leaf (.cert 28 22)))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.leaf (.cert 29 22)) (.leaf (.cert 53 22))) (.split .axisR ⟨3161, 3200⟩ (.split .axisR ⟨1263, 1280⟩ (.leaf (.cert 23 20)) (.leaf (.cert 6 21))) (.split .axisR ⟨6329, 6400⟩ (.leaf (.cert 7 20)) (.leaf (.cert 14 22)))))) (.split .axisR ⟨157, 160⟩ (.leaf (.cert 15 22)) (.leaf (.cert 16 22)))) (.split .axisV ⟨29, 512⟩ (.split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 17 21)) (.leaf (.cert 18 21))) (.split .axisR ⟨1577, 1600⟩ (.leaf (.cert 19 21)) (.leaf (.cert 21 21)))) (.leaf (.exclNonFourier)))) (.leaf (.cert 22 21))))),
    .split .axisB ⟨57, 64⟩ (.split .axisV ⟨87, 640⟩ (.split .axisB ⟨111, 128⟩ (.split .axisV ⟨29, 256⟩ (.split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.split .axisR ⟨3119, 3200⟩ (.leaf (.cert 7 21)) (.leaf (.cert 17 22))) (.split .axisR ⟨3133, 3200⟩ (.leaf (.cert 18 22)) (.leaf (.cert 19 22)))) (.split .axisR ⟨1577, 1600⟩ (.split .axisR ⟨3147, 3200⟩ (.leaf (.cert 21 22)) (.leaf (.cert 22 22))) (.split .axisR ⟨3161, 3200⟩ (.split .axisR ⟨1263, 1280⟩ (.leaf (.cert 23 21)) (.leaf (.cert 1 17))) (.split .axisR ⟨6329, 6400⟩ (.leaf (.cert 4 19)) (.leaf (.cert 13 21)))))) (.split .axisB ⟨219, 256⟩ (.split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 23 22)) (.leaf (.cert 1 18))) (.split .axisR ⟨1577, 1600⟩ (.leaf (.cert 3 20)) (.leaf (.cert 4 20)))) (.leaf (.cert 12 22)))) (.split .axisV ⟨29, 256⟩ (.split .axisB ⟨225, 256⟩ (.split .axisR ⟨157, 160⟩ (.split .axisR ⟨1563, 1600⟩ (.leaf (.cert 13 22)) (.leaf (.cert 0 14))) (.split .axisR ⟨1577, 1600⟩ (.leaf (.cert 11 22)) (.leaf (.cert 34 23)))) (.leaf (.cert 35 23))) (.leaf (.cert 36 23)))) (.leaf (.cert 37 23))) (.leaf (.cert 38 23)),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier),
    .leaf (.exclNonFourier)
  ]
}

set_option maxHeartbeats 1000000 in
theorem slab2_ok :
    checkRootGrid3D (checkExtLeaf true true highRhoFourierExcls highRhoLeafShards) slab2Box slab2Grid = true := by
  decide +kernel

def highRhoSlabs : List Interval1Q := [
  ⟨⟨15, 16⟩, ⟨191, 200⟩⟩,
  ⟨⟨191, 200⟩, ⟨389, 400⟩⟩,
  ⟨⟨389, 400⟩, ⟨99, 100⟩⟩
]

theorem highRhoSlabs_cover_ok :
    checkIntervals1D highRhoDomain.rLo highRhoDomain.rHi highRhoSlabs = true := by
  decide +kernel

end YuQ9.Exterior.Claim5aData
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Exterior.Claim5bEval`: Pure-Kernel Ball96Ext Checks for Claim 5b (`ρ ∈ [99/100, 1)`)

Pure `Init` + `YuQ9.Cert.Ball96Ext` (ZERO Mathlib imports) so all numerical checks run
via `decide +kernel` at GMP speed:
* **Discrete band `[99/100, 9999/10000]`**: all `10` contiguous rational Courtade–Kumar
  intervals from `refs/q9_audit_bundle/exterior_q9_certs.json`, certifying
  `Φ(u) ≤ cap` on `[0, 1 - 10⁻⁸]` via 2nd-order Taylor-Lagrange bisection trees (`IvTree`),
  the tiny-tail bound on `[1 - 10⁻⁸, 1]`, and strict positivity of the master margin.
* **Analytic tail `[9999/10000, 1)`**: `c₂ = 780`, `A = 650`, `c₃,max = 650 / ln 20000`,
  certifying `Φ(u) ≤ 0` on `[0, 99/100]` via an 8-leaf `IvTree`, and strict positivity of
  `780 · (35/32) + 325 - (650 / (2 ln 20000)) · (1/20000)^(347/6250) - 1152 > 0`.
-/

namespace YuQ9.Exterior.Claim5bEval

open YuHalf.Cert

/-! ## Binary Subdivision Tree and Potential Enclosures -/

/-- Explicit binary subdivision tree over `[a, b]` (midpoint splits). -/
inductive IvTree where
  | leaf : IvTree
  | split : IvTree → IvTree → IvTree
  deriving Repr, DecidableEq

/-- `F₉(u) = 36 u² + 126 u⁴ + 84 u⁶ + 9 u⁸` (Horner in `u²`). -/
def F9B (u : B) : B :=
  B.withStrict (B.sq u) fun u2 =>
    B.mul (B.add (B.mul (B.add (B.mul (B.add (B.mul (B.ofInt 9) u2) (B.ofInt 84)) u2)
      (B.ofInt 126)) u2) (B.ofInt 36)) u2

/-- `F₉'(u) = 72 u + 504 u³ + 504 u⁵ + 72 u⁷`. -/
def F9pB (u : B) : B :=
  B.withStrict (B.sq u) fun u2 =>
    B.mul u (B.add (B.mul (B.add (B.mul (B.add (B.mul (B.ofInt 72) u2) (B.ofInt 504)) u2)
      (B.ofInt 504)) u2) (B.ofInt 72))

/-- `F₉''(u) = 72 + 1512 u² + 2520 u⁴ + 504 u⁶`. -/
def F9ppB (u : B) : B :=
  B.withStrict (B.sq u) fun u2 =>
    B.add (B.mul (B.add (B.mul (B.add (B.mul (B.ofInt 504) u2) (B.ofInt 2520)) u2)
      (B.ofInt 1512)) u2) (B.ofInt 72)

/-- `|x| = max x (-x)`. -/
def absB (a : B) : B :=
  B.max a (B.neg a)

/-- Potential `Φ(u) = c₂ (1 - u)(1 + u - rl²) + c₃ h₂((1 + u)/2) - (255 - F₉(u))`. -/
def phiB (c2 c3 rl2 u : B) : B :=
  let t1 := B.mul c2 (B.mul (B.sub B.one u) (B.sub (B.add B.one u) rl2))
  let t2 := B.mul c3 (B.h2Ball (B.scalePow2 (B.add B.one u) (-1)))
  let t3 := B.sub (B.ofInt 255) (F9B u)
  B.sub (B.add t1 t2) t3

/-- Derivative `Φ'(u) = c₂ (rl² - 2 u) + (c₃ / 2) ln((1 - u)/(1 + u)) + F₉'(u)`. -/
def phipB (c2 c3 rl2 u : B) : B :=
  let t1 := B.mul c2 (B.sub rl2 (B.scalePow2 u 1))
  let t2 := B.mul (B.scalePow2 c3 (-1)) (B.log (B.div (B.sub B.one u) (B.add B.one u)))
  B.add (B.add t1 t2) (F9pB u)

/-- Second-order Taylor upper bound on `[aNum/den, bNum/den]` (`aNum ≤ bNum < den`):
`Φ(m) + |Φ'(m)| h + (1/2) max(0, F₉''(b) - 2 c₂ - c₃ / (1 - a²)) h² ≤ cap`,
where `m = (a + b)/2` and `h = (b - a)/2`. -/
def checkPhiLeaf (c2 c3 rl2 cap : B) (aNum bNum den : Nat) : Bool :=
  B.withStrict (B.ofRat (Int.ofNat aNum) den) fun aB =>
  B.withStrict (B.ofRat (Int.ofNat bNum) den) fun bB =>
  B.withStrict (B.ofRat (Int.ofNat (Nat.add aNum bNum)) (Nat.mul 2 den)) fun mB =>
  B.withStrict (B.ofRat (Int.ofNat (Nat.sub bNum aNum)) (Nat.mul 2 den)) fun hB =>
    let m2Raw := B.sub (B.sub (F9ppB bB) (B.scalePow2 c2 1)) (B.div c3 (B.sub B.one (B.sq aB)))
    let m2Pos := B.max B.zero m2Raw
    let ub := B.add (B.add (phiB c2 c3 rl2 mB) (B.mul (absB (phipB c2 c3 rl2 mB)) hB))
      (B.scalePow2 (B.mul m2Pos (B.sq hB)) (-1))
    B.le ub cap

/-- Walk an `IvTree`, verifying `checkPhiLeaf` at every leaf with exact dyadic midpoint splits. -/
def checkPhiTree (c2 c3 rl2 cap : B) : IvTree → Nat → Nat → Nat → Bool
  | .leaf, aNum, bNum, den => checkPhiLeaf c2 c3 rl2 cap aNum bNum den
  | .split l r, aNum, bNum, den =>
    let mid := Nat.add aNum bNum
    let den2 := Nat.mul 2 den
    band (checkPhiTree c2 c3 rl2 cap l (Nat.mul 2 aNum) mid den2)
         (checkPhiTree c2 c3 rl2 cap r mid (Nat.mul 2 bNum) den2)

/-! ## Part 1: Analytic Tail `[9999/10000, 1)` -/

/-- `c₃,max = 650 / ln(20000)`. -/
def c3MaxB : B :=
  B.div (B.ofInt 650) (B.log (B.ofInt 20000))

/-- 8-leaf subdivision tree certifying `Φ(u) ≤ 0` on `[0, 99/100]` for the analytic tail. -/
def tailBodyTree : IvTree :=
  .split (.split .leaf (.split .leaf .leaf))
         (.split (.split .leaf .leaf) (.split .leaf (.split .leaf .leaf)))

/-- Certifies `Φ(u) ≤ 0` for all `u ∈ [0, 99/100]` at `c₂ = 780`, `c₃ = c₃,max`, `rl = 9999/10000`. -/
def checkTailBody : Bool :=
  B.withStrict (B.ofInt 780) fun c2 =>
  B.withStrict c3MaxB fun c3 =>
  B.withStrict (B.sq (B.ofRat 9999 10000)) fun rl2 =>
    checkPhiTree c2 c3 rl2 B.zero tailBodyTree 0 99 100

/-- Analytic tail final margin:
`780 · (35/32) + 325 - (650 / (2 ln 20000)) · (1/20000)^(347/6250) - 1152 > 0`. -/
def checkTailMargin : Bool :=
  let nuDivEpsHi :=
    B.mul (B.div (B.ofInt 650) (B.scalePow2 (B.log (B.ofInt 20000)) 1))
          (B.rpow (B.ofRat 1 20000) (B.ofRat 347 6250))
  let margin :=
    B.sub (B.sub (B.add (B.ofRat 27300 32) (B.ofInt 325)) nuDivEpsHi) (B.ofInt 1152)
  B.pos margin

theorem checkTailBody_ok : checkTailBody = true := by decide +kernel
theorem checkTailMargin_ok : checkTailMargin = true := by decide +kernel

/-! ## Part 2: Discrete Band `[99/100, 9999/10000]` (10 Contiguous Intervals) -/

/-- Exact rational parameters for one discrete Courtade–Kumar interval `[rl, rh]`. -/
structure CKBox where
  rlNum  : Nat
  rhNum  : Nat
  rDen   : Nat
  c2Num  : Nat
  c2Den  : Nat
  c3Num  : Nat
  c3Den  : Nat
  capNum : Nat
  tree   : IvTree

/-- All `10` contiguous Courtade–Kumar intervals covering `[99/100, 9999/10000]`
from `refs/q9_audit_bundle/exterior_q9_certs.json` (with `cap = capNum / 1000000`). -/
def ckBoxes : Fin 10 → CKBox
  | ⟨0, _⟩ => {
      rlNum := 1980, rhNum := 1981, rDen := 2000,
      c2Num := 1716, c2Den := 5, c3Num := 1306, c3Den := 5, capNum := 638733,
      tree := .split (.split .leaf (.split (.split .leaf .leaf) (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) .leaf)))) (.split (.split .leaf .leaf) (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf .leaf)))))))) }
  | ⟨1, _⟩ => {
      rlNum := 1981, rhNum := 1983, rDen := 2000,
      c2Num := 1846, c2Den := 5, c3Num := 1251, c3Den := 5, capNum := 566231,
      tree := .split (.split .leaf (.split .leaf (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) .leaf)))) (.split (.split .leaf .leaf) (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split (.split .leaf .leaf) (.split .leaf .leaf)))))))) }
  | ⟨2, _⟩ => {
      rlNum := 1983, rhNum := 1986, rDen := 2000,
      c2Num := 4137, c2Den := 10, c3Num := 2311, c3Den := 10, capNum := 447450,
      tree := .split (.split .leaf (.split .leaf (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) (.split .leaf .leaf))))) (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) .leaf)))))))) }
  | ⟨3, _⟩ => {
      rlNum := 993, rhNum := 994, rDen := 1000,
      c2Num := 2163, c2Den := 5, c3Num := 1119, c3Den := 5, capNum := 447099,
      tree := .split (.split .leaf (.split .leaf (.split .leaf (.split (.split .leaf .leaf) (.split .leaf .leaf))))) (.split (.split (.split (.split .leaf .leaf) .leaf) .leaf) (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf .leaf)))))) }
  | ⟨4, _⟩ => {
      rlNum := 994, rhNum := 995, rDen := 1000,
      c2Num := 2337, c2Den := 5, c3Num := 1044, c3Den := 5, capNum := 373590,
      tree := .split (.split .leaf (.split .leaf (.split .leaf (.split .leaf .leaf)))) (.split (.split (.split (.split .leaf .leaf) .leaf) .leaf) (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf .leaf)))))))) }
  | ⟨5, _⟩ => {
      rlNum := 1990, rhNum := 1993, rDen := 2000,
      c2Num := 5353, c2Den := 10, c3Num := 357, c3Den := 2, capNum := 216646,
      tree := .split (.split .leaf (.split .leaf (.split .leaf (.split .leaf .leaf)))) (.split (.split (.split (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) .leaf) .leaf) .leaf) (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf .leaf))))))))) }
  | ⟨6, _⟩ => {
      rlNum := 1993, rhNum := 1996, rDen := 2000,
      c2Num := 6061, c2Den := 10, c3Num := 1469, c3Den := 10, capNum := 103606,
      tree := .split (.split .leaf (.split .leaf (.split .leaf .leaf))) (.split (.split (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)) .leaf) (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf .leaf)))))))))) }
  | ⟨7, _⟩ => {
      rlNum := 998, rhNum := 999, rDen := 1000,
      c2Num := 3321, c2Den := 5, c3Num := 606, c3Den := 5, capNum := 52134,
      tree := .split (.split .leaf (.split .leaf (.split .leaf .leaf))) (.split (.split (.split (.split .leaf (.split .leaf (.split .leaf .leaf))) (.split (.split (.split .leaf .leaf) .leaf) .leaf)) .leaf) (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf .leaf))))))))) }
  | ⟨8, _⟩ => {
      rlNum := 9990, rhNum := 9996, rDen := 10000,
      c2Num := 7161, c2Den := 10, c3Num := 489, c3Den := 5, capNum := 18666,
      tree := .split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)) .leaf)) (.split .leaf .leaf)) (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf .leaf)))))))))) }
  | ⟨9, _⟩ => {
      rlNum := 9996, rhNum := 9999, rDen := 10000,
      c2Num := 780, c2Den := 1, c3Num := 67, c3Den := 1, capNum := 1526,
      tree := .split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf .leaf))))))))))))) }

/-- Certifies one discrete Courtade–Kumar interval `[rl, rh]`:
1. `Φ(u) ≤ cap` on `[0, 1 - 10⁻⁸]` via `checkPhiTree`,
2. `c₂ · 10⁻⁸ · (2 - rl²) + c₃ · h₂(10⁻⁸ / 2) ≤ cap` (tiny tail `[1 - 10⁻⁸, 1]`),
3. Master margin `c₂ (1 + rh - (29/32) rh²) + c₃ h₂((1 + rl)/2)/(1 - rl) - cap/(1 - rh) - (255 - F₉(rh))/(1 - rh) > 0`. -/
def checkCKBox (bx : CKBox) : Bool :=
  B.withStrict (B.ofRat (Int.ofNat bx.rlNum) bx.rDen) fun rl =>
  B.withStrict (B.ofRat (Int.ofNat bx.rhNum) bx.rDen) fun rh =>
  B.withStrict (B.sq rl) fun rl2 =>
  B.withStrict (B.sq rh) fun rh2 =>
  B.withStrict (B.ofRat (Int.ofNat bx.c2Num) bx.c2Den) fun c2 =>
  B.withStrict (B.ofRat (Int.ofNat bx.c3Num) bx.c3Den) fun c3 =>
  B.withStrict (B.ofRat (Int.ofNat bx.capNum) 1000000) fun cap =>
    let okBody := checkPhiTree c2 c3 rl2 cap bx.tree 0 99999999 100000000
    let etaTiny := B.ofRat 1 100000000
    let tinyUb := B.add (B.mul c2 (B.mul etaTiny (B.sub B.two rl2)))
      (B.mul c3 (B.h2Ball (B.scalePow2 etaTiny (-1))))
    let okTiny := B.le tinyUb cap
    let wB := B.ofRat 29 32
    let margin :=
      B.sub
        (B.sub
          (B.add
            (B.mul c2 (B.sub (B.add B.one rh) (B.mul wB rh2)))
            (B.mul c3 (B.div (B.h2Ball (B.scalePow2 (B.add B.one rl) (-1))) (B.sub B.one rl))))
          (B.div cap (B.sub B.one rh)))
        (B.div (B.sub (B.ofInt 255) (F9B rh)) (B.sub B.one rh))
    let okMargin := B.pos margin
    band okBody (band okTiny okMargin)

theorem checkCKBoxes_ok : ∀ k : Fin 10, checkCKBox (ckBoxes k) = true := by
  decide +kernel

end YuQ9.Exterior.Claim5bEval


