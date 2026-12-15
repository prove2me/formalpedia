-- Prove2me | Definitions.hex_38.hex_92.Def_YuQ9_E718
-- name    : YuQ9_E718
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-15T02:05:06.043758+00:00
-- url     : https://prove2.me/theorems/3892c6e8-ea88-5593-8507-47e06d2446e4

import Definitions.hex_22.hex_36.Def_YuQ9_E717
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

namespace YuQ9.Exterior.Claim4ScalarDataHighLor

open YuQ9.Ell.PolySOSEval YuQ9.Exterior.Claim4ScalarEval

def lorBx0 : Claim4BoxCert := {
  rLo := ⟨21, 50⟩
  rHi := ⟨17, 40⟩
  nu := ⟨839, 500⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨1557259, 10000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := [⟨⟨17, 20⟩, ⟨1547169, 2000⟩, ⟨289, 125000⟩⟩, ⟨⟨9, 10⟩, ⟨1533119, 2000⟩, ⟨301, 500000⟩⟩, ⟨⟨19, 20⟩, ⟨2937743, 2500⟩, ⟨153, 1000000⟩⟩]
  segs := [⟨0, 7, 10, (.split (.split (.split .leaf (.split (.split .leaf (.split .leaf (.split .leaf .leaf))) .leaf)) .leaf) .leaf)⟩, ⟨7, 8, 10, .leaf⟩, ⟨8, 9, 10, .leaf⟩, ⟨9, 10, 10, .leaf⟩]
}

def lorBx1 : Claim4BoxCert := {
  rLo := ⟨17, 40⟩
  rHi := ⟨43, 100⟩
  nu := ⟨4419, 2500⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨1567697, 10000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := [⟨⟨17, 20⟩, ⟨1541513, 2000⟩, ⟨289, 125000⟩⟩, ⟨⟨9, 10⟩, ⟨1531449, 2000⟩, ⟨301, 500000⟩⟩, ⟨⟨19, 20⟩, ⟨11742621, 10000⟩, ⟨153, 1000000⟩⟩]
  segs := [⟨0, 7, 10, (.split (.split (.split .leaf (.split (.split .leaf (.split .leaf (.split .leaf .leaf))) .leaf)) .leaf) .leaf)⟩, ⟨7, 8, 10, .leaf⟩, ⟨8, 9, 10, .leaf⟩, ⟨9, 10, 10, .leaf⟩]
}

def lorBx2 : Claim4BoxCert := {
  rLo := ⟨43, 100⟩
  rHi := ⟨87, 200⟩
  nu := ⟨4653, 2500⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨789177, 5000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := [⟨⟨17, 20⟩, ⟨7678811, 10000⟩, ⟨289, 125000⟩⟩, ⟨⟨9, 10⟩, ⟨7648719, 10000⟩, ⟨301, 500000⟩⟩, ⟨⟨19, 20⟩, ⟨733381, 625⟩, ⟨153, 1000000⟩⟩]
  segs := [⟨0, 7, 10, (.split (.split (.split .leaf (.split (.split .leaf (.split .leaf (.split .leaf .leaf))) .leaf)) .leaf) .leaf)⟩, ⟨7, 8, 10, .leaf⟩, ⟨8, 9, 10, .leaf⟩, ⟨9, 10, 10, .leaf⟩]
}

def lorBx3 : Claim4BoxCert := {
  rLo := ⟨87, 200⟩
  rHi := ⟨11, 25⟩
  nu := ⟨19589, 10000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨794617, 5000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := [⟨⟨17, 20⟩, ⟨7649577, 10000⟩, ⟨2829, 1000000⟩⟩, ⟨⟨9, 10⟩, ⟨1528003, 2000⟩, ⟨31, 40000⟩⟩, ⟨⟨19, 20⟩, ⟨732837, 625⟩, ⟨47, 250000⟩⟩]
  segs := [⟨0, 7, 10, (.split (.split (.split .leaf (.split (.split .leaf (.split .leaf (.split .leaf .leaf))) .leaf)) .leaf) .leaf)⟩, ⟨7, 8, 10, .leaf⟩, ⟨8, 9, 10, .leaf⟩, ⟨9, 10, 10, .leaf⟩]
}

def lorBx4 : Claim4BoxCert := {
  rLo := ⟨11, 25⟩
  rHi := ⟨89, 200⟩
  nu := ⟨1288, 625⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨800171, 5000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := [⟨⟨17, 20⟩, ⟨380993, 500⟩, ⟨2829, 1000000⟩⟩, ⟨⟨9, 10⟩, ⟨7631129, 10000⟩, ⟨31, 40000⟩⟩, ⟨⟨19, 20⟩, ⟨5858253, 5000⟩, ⟨47, 250000⟩⟩]
  segs := [⟨0, 7, 10, (.split (.split (.split .leaf (.split .leaf (.split (.split (.split (.split .leaf .leaf) .leaf) .leaf) .leaf))) .leaf) .leaf)⟩, ⟨7, 8, 10, .leaf⟩, ⟨8, 9, 10, .leaf⟩, ⟨9, 10, 10, .leaf⟩]
}

def lorBx5 : Claim4BoxCert := {
  rLo := ⟨89, 200⟩
  rHi := ⟨9, 20⟩
  nu := ⟨2709, 1250⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨805841, 5000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := [⟨⟨17, 20⟩, ⟨151793, 200⟩, ⟨2829, 1000000⟩⟩, ⟨⟨9, 10⟩, ⟨7622057, 10000⟩, ⟨31, 40000⟩⟩, ⟨⟨19, 20⟩, ⟨5853717, 5000⟩, ⟨47, 250000⟩⟩]
  segs := [⟨0, 7, 10, (.split (.split (.split .leaf (.split .leaf (.split (.split (.split (.split .leaf .leaf) .leaf) .leaf) .leaf))) .leaf) .leaf)⟩, ⟨7, 8, 10, .leaf⟩, ⟨8, 9, 10, .leaf⟩, ⟨9, 10, 10, .leaf⟩]
}

def lorBx6 : Claim4BoxCert := {
  rLo := ⟨9, 20⟩
  rHi := ⟨181, 400⟩
  nu := ⟨22221, 10000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨1617441, 10000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := [⟨⟨17, 20⟩, ⟨189359, 250⟩, ⟨1711, 500000⟩⟩, ⟨⟨9, 10⟩, ⟨152349, 200⟩, ⟨197, 200000⟩⟩, ⟨⟨19, 20⟩, ⟨11702827, 10000⟩, ⟨233, 1000000⟩⟩]
  segs := [⟨0, 7, 10, (.split (.split (.split .leaf (.split .leaf (.split (.split (.split .leaf .leaf) .leaf) .leaf))) .leaf) .leaf)⟩, ⟨7, 8, 10, .leaf⟩, ⟨8, 9, 10, .leaf⟩, ⟨9, 10, 10, .leaf⟩]
}

def lorBx7 : Claim4BoxCert := {
  rLo := ⟨181, 400⟩
  rHi := ⟨91, 200⟩
  nu := ⟨11391, 5000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨1623259, 10000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := [⟨⟨17, 20⟩, ⟨472434, 625⟩, ⟨1711, 500000⟩⟩, ⟨⟨9, 10⟩, ⟨1522559, 2000⟩, ⟨197, 200000⟩⟩, ⟨⟨19, 20⟩, ⟨2924543, 2500⟩, ⟨233, 1000000⟩⟩]
  segs := [⟨0, 7, 10, (.split (.split (.split .leaf (.split .leaf (.split (.split (.split .leaf (.split .leaf .leaf)) .leaf) .leaf))) .leaf) .leaf)⟩, ⟨7, 8, 10, .leaf⟩, ⟨8, 9, 10, .leaf⟩, ⟨9, 10, 10, .leaf⟩]
}

def lorBx8 : Claim4BoxCert := {
  rLo := ⟨91, 200⟩
  rHi := ⟨183, 400⟩
  nu := ⟨4671, 2000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨1629139, 10000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := [⟨⟨17, 20⟩, ⟨3771701, 5000⟩, ⟨1711, 500000⟩⟩, ⟨⟨9, 10⟩, ⟨7608091, 10000⟩, ⟨197, 200000⟩⟩, ⟨⟨19, 20⟩, ⟨2923367, 2500⟩, ⟨233, 1000000⟩⟩]
  segs := [⟨0, 7, 10, (.split (.split (.split .leaf (.split .leaf (.split (.split (.split .leaf .leaf) .leaf) .leaf))) .leaf) .leaf)⟩, ⟨7, 8, 10, .leaf⟩, ⟨8, 9, 10, .leaf⟩, ⟨9, 10, 10, .leaf⟩]
}

def lorBx9 : Claim4BoxCert := {
  rLo := ⟨183, 400⟩
  rHi := ⟨23, 50⟩
  nu := ⟨23939, 10000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨40877, 250⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := [⟨⟨17, 20⟩, ⟨7527733, 10000⟩, ⟨1711, 500000⟩⟩, ⟨⟨9, 10⟩, ⟨7603339, 10000⟩, ⟨197, 200000⟩⟩, ⟨⟨19, 20⟩, ⟨2337743, 2000⟩, ⟨233, 1000000⟩⟩]
  segs := [⟨0, 7, 10, (.split (.split (.split .leaf (.split .leaf (.split (.split (.split .leaf (.split .leaf .leaf)) .leaf) .leaf))) .leaf) .leaf)⟩, ⟨7, 8, 10, .leaf⟩, ⟨8, 9, 10, .leaf⟩, ⟨9, 10, 10, .leaf⟩]
}

def lorBx10 : Claim4BoxCert := {
  rLo := ⟨23, 50⟩
  rHi := ⟨37, 80⟩
  nu := ⟨24537, 10000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨820541, 5000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := [⟨⟨17, 20⟩, ⟨7511937, 10000⟩, ⟨1711, 500000⟩⟩, ⟨⟨9, 10⟩, ⟨7598537, 10000⟩, ⟨197, 200000⟩⟩, ⟨⟨19, 20⟩, ⟨11683913, 10000⟩, ⟨233, 1000000⟩⟩]
  segs := [⟨0, 7, 10, (.split (.split (.split .leaf (.split .leaf (.split (.split .leaf (.split .leaf .leaf)) .leaf))) .leaf) .leaf)⟩, ⟨7, 8, 10, .leaf⟩, ⟨8, 9, 10, .leaf⟩, ⟨9, 10, 10, .leaf⟩]
}

def lorBx11 : Claim4BoxCert := {
  rLo := ⟨37, 80⟩
  rHi := ⟨93, 200⟩
  nu := ⟨12573, 5000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨1647147, 10000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := [⟨⟨17, 20⟩, ⟨1874003, 2500⟩, ⟨1711, 500000⟩⟩, ⟨⟨9, 10⟩, ⟨1518737, 2000⟩, ⟨197, 200000⟩⟩, ⟨⟨19, 20⟩, ⟨11679061, 10000⟩, ⟨233, 1000000⟩⟩]
  segs := [⟨0, 7, 10, (.split (.split (.split .leaf (.split .leaf (.split (.split .leaf (.split (.split .leaf .leaf) .leaf)) .leaf))) .leaf) .leaf)⟩, ⟨7, 8, 10, .leaf⟩, ⟨8, 9, 10, .leaf⟩, ⟨9, 10, 10, .leaf⟩]
}

def lorBx12 : Claim4BoxCert := {
  rLo := ⟨93, 200⟩
  rHi := ⟨187, 400⟩
  nu := ⟨30069, 10000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨2046047, 10000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := [⟨⟨9, 10⟩, ⟨12741269, 10000⟩, ⟨309, 250000⟩⟩, ⟨⟨19, 20⟩, ⟨5679971, 5000⟩, ⟨289, 1000000⟩⟩]
  segs := [⟨0, 4, 5, (.split (.split (.split .leaf (.split (.split .leaf (.split (.split .leaf .leaf) .leaf)) .leaf)) .leaf) .leaf)⟩, ⟨8, 9, 10, .leaf⟩, ⟨9, 10, 10, .leaf⟩]
}

def lorBx13 : Claim4BoxCert := {
  rLo := ⟨187, 400⟩
  rHi := ⟨47, 100⟩
  nu := ⟨30803, 10000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨2052741, 10000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := [⟨⟨9, 10⟩, ⟨6360421, 5000⟩, ⟨309, 250000⟩⟩, ⟨⟨19, 20⟩, ⟨5677293, 5000⟩, ⟨289, 1000000⟩⟩]
  segs := [⟨0, 4, 5, (.split (.split (.split .leaf (.split (.split .leaf (.split .leaf (.split (.split .leaf .leaf) .leaf))) .leaf)) .leaf) .leaf)⟩, ⟨8, 9, 10, .leaf⟩, ⟨9, 10, 10, .leaf⟩]
}

def lorBx14 : Claim4BoxCert := {
  rLo := ⟨47, 100⟩
  rHi := ⟨189, 400⟩
  nu := ⟨31553, 10000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨2059503, 10000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := [⟨⟨9, 10⟩, ⟨12700251, 10000⟩, ⟨309, 250000⟩⟩, ⟨⟨19, 20⟩, ⟨11349177, 10000⟩, ⟨289, 1000000⟩⟩]
  segs := [⟨0, 4, 5, (.split (.split (.split .leaf (.split (.split .leaf (.split .leaf (.split (.split .leaf .leaf) .leaf))) .leaf)) .leaf) .leaf)⟩, ⟨8, 9, 10, .leaf⟩, ⟨9, 10, 10, .leaf⟩]
}

def lorBx15 : Claim4BoxCert := {
  rLo := ⟨189, 400⟩
  rHi := ⟨19, 40⟩
  nu := ⟨32319, 10000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨2066331, 10000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := [⟨⟨9, 10⟩, ⟨1584937, 1250⟩, ⟨309, 250000⟩⟩, ⟨⟨19, 20⟩, ⟨2268743, 2000⟩, ⟨289, 1000000⟩⟩]
  segs := [⟨0, 4, 5, (.split (.split (.split .leaf (.split (.split .leaf (.split .leaf (.split (.split .leaf .leaf) .leaf))) .leaf)) .leaf) .leaf)⟩, ⟨8, 9, 10, .leaf⟩, ⟨9, 10, 10, .leaf⟩]
}

def lorBx16 : Claim4BoxCert := {
  rLo := ⟨19, 40⟩
  rHi := ⟨191, 400⟩
  nu := ⟨33099, 10000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨2073227, 10000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := [⟨⟨9, 10⟩, ⟨791161, 625⟩, ⟨309, 250000⟩⟩, ⟨⟨19, 20⟩, ⟨5669099, 5000⟩, ⟨289, 1000000⟩⟩]
  segs := [⟨0, 4, 5, (.split (.split (.split .leaf (.split (.split .leaf (.split .leaf (.split (.split .leaf .leaf) .leaf))) .leaf)) .leaf) .leaf)⟩, ⟨8, 9, 10, .leaf⟩, ⟨9, 10, 10, .leaf⟩]
}

def lorBx17 : Claim4BoxCert := {
  rLo := ⟨191, 400⟩
  rHi := ⟨12, 25⟩
  nu := ⟨4237, 1250⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨2080191, 10000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := [⟨⟨9, 10⟩, ⟨789843, 625⟩, ⟨309, 250000⟩⟩, ⟨⟨19, 20⟩, ⟨5666313, 5000⟩, ⟨289, 1000000⟩⟩]
  segs := [⟨0, 4, 5, (.split (.split (.split .leaf (.split (.split .leaf (.split .leaf (.split .leaf .leaf))) .leaf)) .leaf) .leaf)⟩, ⟨8, 9, 10, .leaf⟩, ⟨9, 10, 10, .leaf⟩]
}

def lorBx18 : Claim4BoxCert := {
  rLo := ⟨12, 25⟩
  rHi := ⟨193, 400⟩
  nu := ⟨34709, 10000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨260903, 1250⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := [⟨⟨9, 10⟩, ⟨6308117, 5000⟩, ⟨383, 250000⟩⟩, ⟨⟨19, 20⟩, ⟨11327, 10⟩, ⟨179, 500000⟩⟩]
  segs := [⟨0, 4, 5, (.split (.split (.split .leaf (.split (.split .leaf (.split .leaf (.split .leaf (.split .leaf .leaf)))) .leaf)) .leaf) .leaf)⟩, ⟨8, 9, 10, .leaf⟩, ⟨9, 10, 10, .leaf⟩]
}

def lorBx19 : Claim4BoxCert := {
  rLo := ⟨193, 400⟩
  rHi := ⟨97, 200⟩
  nu := ⟨35539, 10000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨2094327, 10000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := [⟨⟨9, 10⟩, ⟨1259481, 1000⟩, ⟨383, 250000⟩⟩, ⟨⟨19, 20⟩, ⟨11321317, 10000⟩, ⟨179, 500000⟩⟩]
  segs := [⟨0, 4, 5, (.split (.split (.split .leaf (.split (.split .leaf (.split .leaf (.split .leaf (.split .leaf .leaf)))) .leaf)) .leaf) .leaf)⟩, ⟨8, 9, 10, .leaf⟩, ⟨9, 10, 10, .leaf⟩]
}

def lorBx20 : Claim4BoxCert := {
  rLo := ⟨97, 200⟩
  rHi := ⟨39, 80⟩
  nu := ⟨7277, 2000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨2101501, 10000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := [⟨⟨9, 10⟩, ⟨12573217, 10000⟩, ⟨383, 250000⟩⟩, ⟨⟨19, 20⟩, ⟨11315579, 10000⟩, ⟨179, 500000⟩⟩]
  segs := [⟨0, 4, 5, (.split (.split (.split .leaf (.split (.split .leaf (.split .leaf (.split .leaf (.split .leaf .leaf)))) .leaf)) .leaf) .leaf)⟩, ⟨8, 9, 10, .leaf⟩, ⟨9, 10, 10, .leaf⟩]
}

def lorBx21 : Claim4BoxCert := {
  rLo := ⟨39, 80⟩
  rHi := ⟨49, 100⟩
  nu := ⟨2328, 625⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨421749, 2000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := [⟨⟨9, 10⟩, ⟨3137863, 2500⟩, ⟨383, 250000⟩⟩, ⟨⟨19, 20⟩, ⟨11309783, 10000⟩, ⟨179, 500000⟩⟩]
  segs := [⟨0, 4, 5, (.split (.split (.split .leaf (.split (.split .leaf (.split .leaf (.split .leaf .leaf))) .leaf)) .leaf) .leaf)⟩, ⟨8, 9, 10, .leaf⟩, ⟨9, 10, 10, .leaf⟩]
}

def lorBx22 : Claim4BoxCert := {
  rLo := ⟨49, 100⟩
  rHi := ⟨197, 400⟩
  nu := ⟨38129, 10000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨1058031, 5000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := [⟨⟨9, 10⟩, ⟨2505903, 2000⟩, ⟨383, 250000⟩⟩, ⟨⟨19, 20⟩, ⟨11303929, 10000⟩, ⟨179, 500000⟩⟩]
  segs := [⟨0, 4, 5, (.split (.split (.split .leaf (.split .leaf (.split (.split (.split (.split .leaf .leaf) .leaf) .leaf) .leaf))) .leaf) .leaf)⟩, ⟨8, 9, 10, .leaf⟩, ⟨9, 10, 10, .leaf⟩]
}

def lorBx23 : Claim4BoxCert := {
  rLo := ⟨197, 400⟩
  rHi := ⟨99, 200⟩
  nu := ⟨39027, 10000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨530863, 2500⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := [⟨⟨9, 10⟩, ⟨2501481, 2000⟩, ⟨383, 250000⟩⟩, ⟨⟨19, 20⟩, ⟨5649009, 5000⟩, ⟨179, 500000⟩⟩]
  segs := [⟨0, 4, 5, (.split (.split (.split .leaf (.split .leaf (.split (.split (.split (.split .leaf .leaf) .leaf) .leaf) .leaf))) .leaf) .leaf)⟩, ⟨8, 9, 10, .leaf⟩, ⟨9, 10, 10, .leaf⟩]
}

def lorBx24 : Claim4BoxCert := {
  rLo := ⟨99, 200⟩
  rHi := ⟨1, 2⟩
  nu := ⟨40879, 10000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨534613, 2500⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := [⟨⟨9, 10⟩, ⟨623133, 500⟩, ⟨937, 500000⟩⟩, ⟨⟨19, 20⟩, ⟨11286017, 10000⟩, ⟨443, 1000000⟩⟩]
  segs := [⟨0, 4, 5, (.split (.split (.split .leaf (.split .leaf (.split (.split (.split .leaf .leaf) .leaf) .leaf))) .leaf) .leaf)⟩, ⟨8, 9, 10, .leaf⟩, ⟨9, 10, 10, .leaf⟩]
}

def lorBx25 : Claim4BoxCert := {
  rLo := ⟨1, 2⟩
  rHi := ⟨101, 200⟩
  nu := ⟨8561, 2000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨269219, 1250⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := [⟨⟨9, 10⟩, ⟨1552151, 1250⟩, ⟨937, 500000⟩⟩, ⟨⟨19, 20⟩, ⟨11273777, 10000⟩, ⟨443, 1000000⟩⟩]
  segs := [⟨0, 4, 5, (.split (.split (.split .leaf (.split .leaf (.split (.split (.split .leaf (.split .leaf .leaf)) .leaf) .leaf))) .leaf) .leaf)⟩, ⟨8, 9, 10, .leaf⟩, ⟨9, 10, 10, .leaf⟩]
}

def lorBx26 : Claim4BoxCert := {
  rLo := ⟨101, 200⟩
  rHi := ⟨51, 100⟩
  nu := ⟨5601, 1250⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨2169359, 10000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := [⟨⟨9, 10⟩, ⟨12371039, 10000⟩, ⟨937, 500000⟩⟩, ⟨⟨19, 20⟩, ⟨2815323, 2500⟩, ⟨443, 1000000⟩⟩]
  segs := [⟨0, 4, 5, (.split (.split (.split .leaf (.split .leaf (.split (.split (.split .leaf .leaf) .leaf) .leaf))) .leaf) .leaf)⟩, ⟨8, 9, 10, .leaf⟩, ⟨9, 10, 10, .leaf⟩]
}

def lorBx27 : Claim4BoxCert := {
  rLo := ⟨51, 100⟩
  rHi := ⟨103, 200⟩
  nu := ⟨46891, 10000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨27316, 125⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := [⟨⟨9, 10⟩, ⟨12324143, 10000⟩, ⟨567, 250000⟩⟩, ⟨⟨19, 20⟩, ⟨2249711, 2000⟩, ⟨273, 500000⟩⟩]
  segs := [⟨0, 4, 5, (.split (.split (.split .leaf (.split .leaf (.split (.split .leaf (.split (.split .leaf .leaf) .leaf)) .leaf))) .leaf) .leaf)⟩, ⟨8, 9, 10, .leaf⟩, ⟨9, 10, 10, .leaf⟩]
}

def lorBx28 : Claim4BoxCert := {
  rLo := ⟨103, 200⟩
  rHi := ⟨13, 25⟩
  nu := ⟨24529, 5000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨27519, 125⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := [⟨⟨9, 10⟩, ⟨767282, 625⟩, ⟨567, 250000⟩⟩, ⟨⟨19, 20⟩, ⟨11235563, 10000⟩, ⟨273, 500000⟩⟩]
  segs := [⟨0, 4, 5, (.split (.split (.split .leaf (.split .leaf (.split (.split .leaf (.split .leaf .leaf)) .leaf))) .leaf) .leaf)⟩, ⟨8, 9, 10, .leaf⟩, ⟨9, 10, 10, .leaf⟩]
}

def lorBx29 : Claim4BoxCert := {
  rLo := ⟨13, 25⟩
  rHi := ⟨21, 40⟩
  nu := ⟨5131, 1000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨1109043, 5000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := [⟨⟨9, 10⟩, ⟨6114067, 5000⟩, ⟨567, 250000⟩⟩, ⟨⟨19, 20⟩, ⟨1122231, 1000⟩, ⟨273, 500000⟩⟩]
  segs := [⟨0, 4, 5, (.split (.split (.split .leaf (.split .leaf (.split (.split .leaf (.split .leaf (.split .leaf .leaf))) .leaf))) .leaf) .leaf)⟩, ⟨8, 9, 10, .leaf⟩, ⟨9, 10, 10, .leaf⟩]
}

def lorBx30 : Claim4BoxCert := {
  rLo := ⟨21, 40⟩
  rHi := ⟨211, 400⟩
  nu := ⟨5247, 1000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨445299, 2000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := [⟨⟨9, 10⟩, ⟨12203661, 10000⟩, ⟨2761, 1000000⟩⟩, ⟨⟨19, 20⟩, ⟨11215583, 10000⟩, ⟨687, 1000000⟩⟩]
  segs := [⟨0, 4, 5, (.split (.split (.split .leaf (.split .leaf (.split (.split .leaf (.split .leaf (.split .leaf .leaf))) .leaf))) .leaf) .leaf)⟩, ⟨8, 9, 10, .leaf⟩, ⟨9, 10, 10, .leaf⟩]
}

def lorBx31 : Claim4BoxCert := {
  rLo := ⟨211, 400⟩
  rHi := ⟨53, 100⟩
  nu := ⟨13413, 2500⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨2234987, 10000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := [⟨⟨9, 10⟩, ⟨6089499, 5000⟩, ⟨2761, 1000000⟩⟩, ⟨⟨19, 20⟩, ⟨11208789, 10000⟩, ⟨687, 1000000⟩⟩]
  segs := [⟨0, 4, 5, (.split (.split (.split .leaf (.split .leaf (.split (.split .leaf .leaf) .leaf))) .leaf) .leaf)⟩, ⟨8, 9, 10, .leaf⟩, ⟨9, 10, 10, .leaf⟩]
}

def lorBx32 : Claim4BoxCert := {
  rLo := ⟨53, 100⟩
  rHi := ⟨213, 400⟩
  nu := ⟨54857, 10000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨448713, 2000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := [⟨⟨9, 10⟩, ⟨2430829, 2000⟩, ⟨2761, 1000000⟩⟩, ⟨⟨19, 20⟩, ⟨11201927, 10000⟩, ⟨687, 1000000⟩⟩]
  segs := [⟨0, 4, 5, (.split (.split (.split .leaf (.split .leaf (.split .leaf (.split (.split (.split .leaf .leaf) .leaf) .leaf)))) .leaf) .leaf)⟩, ⟨8, 9, 10, .leaf⟩, ⟨9, 10, 10, .leaf⟩]
}

def lorBx33 : Claim4BoxCert := {
  rLo := ⟨213, 400⟩
  rHi := ⟨107, 200⟩
  nu := ⟨28043, 5000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨225223, 1000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := [⟨⟨9, 10⟩, ⟨12129097, 10000⟩, ⟨2761, 1000000⟩⟩, ⟨⟨19, 20⟩, ⟨2238999, 2000⟩, ⟨687, 1000000⟩⟩]
  segs := [⟨0, 4, 5, (.split (.split (.split .leaf (.split .leaf (.split .leaf (.split (.split (.split .leaf .leaf) .leaf) .leaf)))) .leaf) .leaf)⟩, ⟨8, 9, 10, .leaf⟩, ⟨9, 10, 10, .leaf⟩]
}

def lorBx34 : Claim4BoxCert := {
  rLo := ⟨107, 200⟩
  rHi := ⟨43, 80⟩
  nu := ⟨57339, 10000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨2260981, 10000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := [⟨⟨9, 10⟩, ⟨6051927, 5000⟩, ⟨2761, 1000000⟩⟩, ⟨⟨19, 20⟩, ⟨5593997, 5000⟩, ⟨687, 1000000⟩⟩]
  segs := [⟨0, 4, 5, (.split (.split (.split .leaf (.split .leaf (.split .leaf (.split (.split (.split .leaf .leaf) .leaf) .leaf)))) .leaf) .leaf)⟩, ⟨8, 9, 10, .leaf⟩, ⟨9, 10, 10, .leaf⟩]
}

def lorBx35 : Claim4BoxCert := {
  rLo := ⟨43, 80⟩
  rHi := ⟨27, 50⟩
  nu := ⟨7327, 1250⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨2269821, 10000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := [⟨⟨9, 10⟩, ⟨6039209, 5000⟩, ⟨2761, 1000000⟩⟩, ⟨⟨19, 20⟩, ⟨5590461, 5000⟩, ⟨687, 1000000⟩⟩]
  segs := [⟨0, 4, 5, (.split (.split (.split .leaf (.split .leaf (.split .leaf (.split (.split .leaf .leaf) .leaf)))) .leaf) .leaf)⟩, ⟨8, 9, 10, .leaf⟩, ⟨9, 10, 10, .leaf⟩]
}

def lorBx36 : Claim4BoxCert := {
  rLo := ⟨27, 50⟩
  rHi := ⟨109, 200⟩
  nu := ⟨12249, 2000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨2287769, 10000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := [⟨⟨9, 10⟩, ⟨12026949, 10000⟩, ⟨1609, 500000⟩⟩, ⟨⟨19, 20⟩, ⟨2791641, 2500⟩, ⟨51, 62500⟩⟩]
  segs := [⟨0, 4, 5, (.split (.split (.split .leaf (.split .leaf (.split .leaf (.split (.split .leaf (.split .leaf .leaf)) .leaf)))) .leaf) .leaf)⟩, ⟨8, 9, 10, .leaf⟩, ⟨9, 10, 10, .leaf⟩]
}

def lorBx37 : Claim4BoxCert := {
  rLo := ⟨109, 200⟩
  rHi := ⟨11, 20⟩
  nu := ⟨63977, 10000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨1153041, 5000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := [⟨⟨9, 10⟩, ⟨5987341, 5000⟩, ⟨1609, 500000⟩⟩, ⟨⟨19, 20⟩, ⟨11151913, 10000⟩, ⟨51, 62500⟩⟩]
  segs := [⟨0, 4, 5, (.split (.split (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf .leaf))))) .leaf) .leaf)⟩, ⟨8, 9, 10, .leaf⟩, ⟨9, 10, 10, .leaf⟩]
}

def lorBx38 : Claim4BoxCert := {
  rLo := ⟨11, 20⟩
  rHi := ⟨111, 200⟩
  nu := ⟨13363, 2000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨145298, 625⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := [⟨⟨9, 10⟩, ⟨2384321, 2000⟩, ⟨1609, 500000⟩⟩, ⟨⟨19, 20⟩, ⟨2227393, 2000⟩, ⟨51, 62500⟩⟩]
  segs := [⟨0, 4, 5, (.split (.split (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split (.split .leaf .leaf) .leaf))))) .leaf) .leaf)⟩, ⟨8, 9, 10, .leaf⟩, ⟨9, 10, 10, .leaf⟩]
}

def lorBx39 : Claim4BoxCert := {
  rLo := ⟨111, 200⟩
  rHi := ⟨14, 25⟩
  nu := ⟨17441, 2500⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨585959, 2500⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := [⟨⟨9, 10⟩, ⟨5933853, 5000⟩, ⟨1801, 500000⟩⟩, ⟨⟨19, 20⟩, ⟨1112171, 1000⟩, ⟨1039, 1000000⟩⟩]
  segs := [⟨0, 4, 5, (.split (.split (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf .leaf)))))) .leaf) .leaf)⟩, ⟨8, 9, 10, .leaf⟩, ⟨9, 10, 10, .leaf⟩]
}

def lorBx40 : Claim4BoxCert := {
  rLo := ⟨14, 25⟩
  rHi := ⟨113, 200⟩
  nu := ⟨72827, 10000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨1181647, 5000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := [⟨⟨9, 10⟩, ⟨11812973, 10000⟩, ⟨1801, 500000⟩⟩, ⟨⟨19, 20⟩, ⟨694134, 625⟩, ⟨1039, 1000000⟩⟩]
  segs := [⟨0, 4, 5, (.split (.split (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf .leaf)))))) .leaf) .leaf)⟩, ⟨8, 9, 10, .leaf⟩, ⟨9, 10, 10, .leaf⟩]
}

def lorBx41 : Claim4BoxCert := {
  rLo := ⟨113, 200⟩
  rHi := ⟨57, 100⟩
  nu := ⟨76009, 10000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨2383151, 10000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := [⟨⟨9, 10⟩, ⟨2351479, 2000⟩, ⟨1801, 500000⟩⟩, ⟨⟨19, 20⟩, ⟨5545129, 5000⟩, ⟨1039, 1000000⟩⟩]
  segs := [⟨0, 4, 5, (.split (.split .leaf (.split (.split (.split (.split (.split (.split .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) .leaf)⟩, ⟨8, 9, 10, .leaf⟩, ⟨9, 10, 10, .leaf⟩]
}

def lorBx42 : Claim4BoxCert := {
  rLo := ⟨57, 100⟩
  rHi := ⟨23, 40⟩
  nu := ⟨39657, 5000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨1201709, 5000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := [⟨⟨9, 10⟩, ⟨146262, 125⟩, ⟨4083, 1000000⟩⟩, ⟨⟨19, 20⟩, ⟨2214809, 2000⟩, ⟨117, 100000⟩⟩]
  segs := [⟨0, 4, 5, (.split (.split .leaf (.split (.split (.split (.split (.split (.split .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) .leaf)⟩, ⟨8, 9, 10, .leaf⟩, ⟨9, 10, 10, .leaf⟩]
}

def lorBx43 : Claim4BoxCert := {
  rLo := ⟨23, 40⟩
  rHi := ⟨29, 50⟩
  nu := ⟨41373, 5000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨2424103, 10000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := [⟨⟨9, 10⟩, ⟨2328731, 2000⟩, ⟨4083, 1000000⟩⟩, ⟨⟨19, 20⟩, ⟨11057497, 10000⟩, ⟨117, 100000⟩⟩]
  segs := [⟨0, 4, 5, (.split (.split .leaf (.split (.split (.split (.split (.split .leaf (.split .leaf .leaf)) .leaf) .leaf) .leaf) .leaf)) .leaf)⟩, ⟨8, 9, 10, .leaf⟩, ⟨9, 10, 10, .leaf⟩]
}

def lorBx44 : Claim4BoxCert := {
  rLo := ⟨29, 50⟩
  rHi := ⟨117, 200⟩
  nu := ⟨86311, 10000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨152826, 625⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := [⟨⟨9, 10⟩, ⟨1158547, 1000⟩, ⟨4083, 1000000⟩⟩, ⟨⟨19, 20⟩, ⟨11040607, 10000⟩, ⟨117, 100000⟩⟩]
  segs := [⟨0, 4, 5, (.split (.split .leaf (.split (.split (.split (.split .leaf (.split .leaf .leaf)) .leaf) .leaf) .leaf)) .leaf)⟩, ⟨8, 9, 10, .leaf⟩, ⟨9, 10, 10, .leaf⟩]
}

def lorBx45 : Claim4BoxCert := {
  rLo := ⟨117, 200⟩
  rHi := ⟨59, 100⟩
  nu := ⟨22503, 2500⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨2466767, 10000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := [⟨⟨9, 10⟩, ⟨1440799, 1250⟩, ⟨4809, 1000000⟩⟩, ⟨⟨19, 20⟩, ⟨2204673, 2000⟩, ⟨69, 50000⟩⟩]
  segs := [⟨0, 4, 5, (.split (.split .leaf (.split (.split (.split (.split .leaf (.split (.split .leaf .leaf) .leaf)) .leaf) .leaf) .leaf)) .leaf)⟩, ⟨8, 9, 10, .leaf⟩, ⟨9, 10, 10, .leaf⟩]
}

def lorBx46 : Claim4BoxCert := {
  rLo := ⟨59, 100⟩
  rHi := ⟨119, 200⟩
  nu := ⟨18771, 2000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨155548, 625⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := [⟨⟨9, 10⟩, ⟨2293281, 2000⟩, ⟨4809, 1000000⟩⟩, ⟨⟨19, 20⟩, ⟨2201153, 2000⟩, ⟨69, 50000⟩⟩]
  segs := [⟨0, 4, 5, (.split (.split .leaf (.split (.split (.split (.split .leaf (.split .leaf (.split .leaf .leaf))) .leaf) .leaf) .leaf)) .leaf)⟩, ⟨8, 9, 10, .leaf⟩, ⟨9, 10, 10, .leaf⟩]
}

def lorBx47 : Claim4BoxCert := {
  rLo := ⟨119, 200⟩
  rHi := ⟨3, 5⟩
  nu := ⟨19569, 2000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨627807, 2500⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := [⟨⟨9, 10⟩, ⟨11405501, 10000⟩, ⟨4809, 1000000⟩⟩, ⟨⟨19, 20⟩, ⟨10987797, 10000⟩, ⟨69, 50000⟩⟩]
  segs := [⟨0, 4, 5, (.split (.split .leaf (.split (.split (.split (.split .leaf (.split .leaf (.split .leaf .leaf))) .leaf) .leaf) .leaf)) .leaf)⟩, ⟨8, 9, 10, .leaf⟩, ⟨9, 10, 10, .leaf⟩]
}

def lorBx48 : Claim4BoxCert := {
  rLo := ⟨3, 5⟩
  rHi := ⟨121, 200⟩
  nu := ⟨25497, 2500⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨2534159, 10000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := [⟨⟨9, 10⟩, ⟨5671831, 5000⟩, ⟨4809, 1000000⟩⟩, ⟨⟨19, 20⟩, ⟨2742363, 2500⟩, ⟨69, 50000⟩⟩]
  segs := [⟨0, 4, 5, (.split (.split .leaf (.split (.split (.split .leaf (.split (.split (.split .leaf .leaf) .leaf) .leaf)) .leaf) .leaf)) .leaf)⟩, ⟨8, 9, 10, .leaf⟩, ⟨9, 10, 10, .leaf⟩]
}

def lorBx49 : Claim4BoxCert := {
  rLo := ⟨121, 200⟩
  rHi := ⟨61, 100⟩
  nu := ⟨62313, 5000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨311257, 1000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := [⟨⟨19, 20⟩, ⟨4709919, 2500⟩, ⟨91, 50000⟩⟩]
  segs := [⟨0, 9, 10, (.split (.split (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split (.split .leaf .leaf) .leaf)))))) .leaf) .leaf)⟩, ⟨9, 10, 10, .leaf⟩]
}

def lorBx50 : Claim4BoxCert := {
  rLo := ⟨61, 100⟩
  rHi := ⟨123, 200⟩
  nu := ⟨129757, 10000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨3138183, 10000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := [⟨⟨19, 20⟩, ⟨9380013, 5000⟩, ⟨91, 50000⟩⟩]
  segs := [⟨0, 9, 10, (.split (.split (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf .leaf)))))) .leaf) .leaf)⟩, ⟨9, 10, 10, .leaf⟩]
}

def lorBx51 : Claim4BoxCert := {
  rLo := ⟨123, 200⟩
  rHi := ⟨31, 50⟩
  nu := ⟨5403, 400⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨632861, 2000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := [⟨⟨19, 20⟩, ⟨9339589, 5000⟩, ⟨91, 50000⟩⟩]
  segs := [⟨0, 9, 10, (.split (.split .leaf (.split (.split (.split (.split (.split (.split .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) .leaf)⟩, ⟨9, 10, 10, .leaf⟩]
}

def lorBx52 : Claim4BoxCert := {
  rLo := ⟨31, 50⟩
  rHi := ⟨5, 8⟩
  nu := ⟨14059, 1000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨3190947, 10000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := [⟨⟨19, 20⟩, ⟨18597117, 10000⟩, ⟨2249, 1000000⟩⟩]
  segs := [⟨0, 9, 10, (.split (.split .leaf (.split (.split (.split (.split (.split .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) .leaf)⟩, ⟨9, 10, 10, .leaf⟩]
}

def lorBx53 : Claim4BoxCert := {
  rLo := ⟨5, 8⟩
  rHi := ⟨63, 100⟩
  nu := ⟨73153, 5000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨1609061, 5000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := [⟨⟨19, 20⟩, ⟨9256913, 5000⟩, ⟨2249, 1000000⟩⟩]
  segs := [⟨0, 9, 10, (.split (.split .leaf (.split (.split (.split (.split (.split .leaf (.split .leaf .leaf)) .leaf) .leaf) .leaf) .leaf)) .leaf)⟩, ⟨9, 10, 10, .leaf⟩]
}

def lorBx54 : Claim4BoxCert := {
  rLo := ⟨63, 100⟩
  rHi := ⟨127, 200⟩
  nu := ⟨19029, 1250⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨3245841, 10000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := [⟨⟨19, 20⟩, ⟨18429287, 10000⟩, ⟨2249, 1000000⟩⟩]
  segs := [⟨0, 9, 10, (.split (.split .leaf (.split (.split (.split (.split .leaf (.split (.split .leaf .leaf) .leaf)) .leaf) .leaf) .leaf)) .leaf)⟩, ⟨9, 10, 10, .leaf⟩]
}

def lorBx55 : Claim4BoxCert := {
  rLo := ⟨127, 200⟩
  rHi := ⟨16, 25⟩
  nu := ⟨1267, 80⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨1637059, 5000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := [⟨⟨19, 20⟩, ⟨458587, 250⟩, ⟨2249, 1000000⟩⟩]
  segs := [⟨0, 9, 10, (.split (.split .leaf (.split (.split (.split (.split .leaf (.split (.split .leaf .leaf) .leaf)) .leaf) .leaf) .leaf)) .leaf)⟩, ⟨9, 10, 10, .leaf⟩]
}

def lorBx56 : Claim4BoxCert := {
  rLo := ⟨16, 25⟩
  rHi := ⟨129, 200⟩
  nu := ⟨82371, 5000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨660593, 2000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := [⟨⟨19, 20⟩, ⟨18256389, 10000⟩, ⟨2249, 1000000⟩⟩]
  segs := [⟨0, 9, 10, (.split (.split .leaf (.split (.split (.split (.split .leaf (.split .leaf (.split (.split .leaf .leaf) .leaf))) .leaf) .leaf) .leaf)) .leaf)⟩, ⟨9, 10, 10, .leaf⟩]
}

def lorBx57 : Claim4BoxCert := {
  rLo := ⟨129, 200⟩
  rHi := ⟨13, 20⟩
  nu := ⟨85671, 5000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨3332397, 10000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := [⟨⟨19, 20⟩, ⟨3633599, 2000⟩, ⟨2997, 1000000⟩⟩]
  segs := [⟨0, 9, 10, (.split (.split .leaf (.split (.split (.split (.split .leaf (.split .leaf (.split .leaf .leaf))) .leaf) .leaf) .leaf)) .leaf)⟩, ⟨9, 10, 10, .leaf⟩]
}

def lorBx58 : Claim4BoxCert := {
  rLo := ⟨13, 20⟩
  rHi := ⟨131, 200⟩
  nu := ⟨89091, 5000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨3362427, 10000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := [⟨⟨19, 20⟩, ⟨9039139, 5000⟩, ⟨2997, 1000000⟩⟩]
  segs := [⟨0, 9, 10, (.split (.split .leaf (.split (.split (.split .leaf (.split (.split (.split (.split .leaf .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf)) .leaf)⟩, ⟨9, 10, 10, .leaf⟩]
}

def lorBx59 : Claim4BoxCert := {
  rLo := ⟨131, 200⟩
  rHi := ⟨33, 50⟩
  nu := ⟨23159, 1250⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨3393069, 10000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := [⟨⟨19, 20⟩, ⟨17987219, 10000⟩, ⟨2997, 1000000⟩⟩]
  segs := [⟨0, 9, 10, (.split (.split .leaf (.split (.split (.split .leaf (.split (.split (.split .leaf (.split .leaf .leaf)) .leaf) .leaf)) .leaf) .leaf)) .leaf)⟩, ⟨9, 10, 10, .leaf⟩]
}

def lorBx60 : Claim4BoxCert := {
  rLo := ⟨33, 50⟩
  rHi := ⟨133, 200⟩
  nu := ⟨9631, 500⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨3424339, 10000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := [⟨⟨19, 20⟩, ⟨8947399, 5000⟩, ⟨2997, 1000000⟩⟩]
  segs := [⟨0, 9, 10, (.split (.split .leaf (.split (.split (.split .leaf (.split (.split .leaf (.split (.split .leaf .leaf) .leaf)) .leaf)) .leaf) .leaf)) .leaf)⟩, ⟨9, 10, 10, .leaf⟩]
}

def lorBx61 : Claim4BoxCert := {
  rLo := ⟨133, 200⟩
  rHi := ⟨67, 100⟩
  nu := ⟨50059, 2500⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨3456251, 10000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := [⟨⟨19, 20⟩, ⟨3560199, 2000⟩, ⟨2997, 1000000⟩⟩]
  segs := [⟨0, 9, 10, (.split (.split .leaf (.split (.split (.split .leaf (.split .leaf .leaf)) .leaf) .leaf)) .leaf)⟩, ⟨9, 10, 10, .leaf⟩]
}

def lorBx62 : Claim4BoxCert := {
  rLo := ⟨67, 100⟩
  rHi := ⟨27, 40⟩
  nu := ⟨208129, 10000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨1744411, 5000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := [⟨⟨19, 20⟩, ⟨17705791, 10000⟩, ⟨2997, 1000000⟩⟩]
  segs := [⟨0, 9, 10, (.split (.split .leaf (.split (.split (.split .leaf (.split .leaf (.split (.split .leaf .leaf) .leaf))) .leaf) .leaf)) .leaf)⟩, ⟨9, 10, 10, .leaf⟩]
}

def lorBx63 : Claim4BoxCert := {
  rLo := ⟨27, 40⟩
  rHi := ⟨17, 25⟩
  nu := ⟨216309, 10000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨3522067, 10000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := [⟨⟨19, 20⟩, ⟨8804583, 5000⟩, ⟨2997, 1000000⟩⟩]
  segs := [⟨0, 9, 10, (.split (.split .leaf (.split (.split (.split .leaf (.split .leaf (.split .leaf (.split .leaf .leaf)))) .leaf) .leaf)) .leaf)⟩, ⟨9, 10, 10, .leaf⟩]
}

def highLorBoxes : List Claim4BoxCert :=
  [lorBx0, lorBx1, lorBx2, lorBx3, lorBx4, lorBx5, lorBx6, lorBx7, lorBx8, lorBx9, lorBx10, lorBx11, lorBx12, lorBx13, lorBx14, lorBx15, lorBx16, lorBx17, lorBx18, lorBx19, lorBx20, lorBx21, lorBx22, lorBx23, lorBx24, lorBx25, lorBx26, lorBx27, lorBx28, lorBx29, lorBx30, lorBx31, lorBx32, lorBx33, lorBx34, lorBx35, lorBx36, lorBx37, lorBx38, lorBx39, lorBx40, lorBx41, lorBx42, lorBx43, lorBx44, lorBx45, lorBx46, lorBx47, lorBx48, lorBx49, lorBx50, lorBx51, lorBx52, lorBx53, lorBx54, lorBx55, lorBx56, lorBx57, lorBx58, lorBx59, lorBx60, lorBx61, lorBx62, lorBx63]

theorem highLor_ok : checkClaim4Band ⟨21, 50⟩ ⟨17, 25⟩ highLorBoxes = true := by decide +kernel

end YuQ9.Exterior.Claim4ScalarDataHighLor
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

namespace YuQ9.Exterior.Claim4ScalarDataHighPure

open YuQ9.Ell.PolySOSEval YuQ9.Exterior.Claim4ScalarEval

private def hpBx0 : Claim4BoxCert := {
  rLo := ⟨17, 25⟩
  rHi := ⟨171, 250⟩
  nu := ⟨65719, 2500⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨4297943, 10000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := []
  segs := [⟨0, 1, 1, (.split (.split .leaf (.split (.split (.split (.split .leaf (.split (.split (.split .leaf .leaf) .leaf) .leaf)) .leaf) .leaf) .leaf)) .leaf)⟩]
}

private def hpBx1 : Claim4BoxCert := {
  rLo := ⟨171, 250⟩
  rHi := ⟨86, 125⟩
  nu := ⟨2167, 80⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨2163771, 5000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := []
  segs := [⟨0, 1, 1, (.split (.split .leaf (.split (.split (.split (.split .leaf (.split (.split .leaf (.split .leaf .leaf)) .leaf)) .leaf) .leaf) .leaf)) .leaf)⟩]
}

private def hpBx2 : Claim4BoxCert := {
  rLo := ⟨86, 125⟩
  rHi := ⟨173, 250⟩
  nu := ⟨279097, 10000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨4357603, 10000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := []
  segs := [⟨0, 1, 1, (.split (.split .leaf (.split (.split (.split (.split .leaf (.split .leaf (.split (.split .leaf .leaf) .leaf))) .leaf) .leaf) .leaf)) .leaf)⟩]
}

private def hpBx3 : Claim4BoxCert := {
  rLo := ⟨173, 250⟩
  rHi := ⟨87, 125⟩
  nu := ⟨71887, 2500⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨4388137, 10000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := []
  segs := [⟨0, 1, 1, (.split (.split .leaf (.split (.split (.split (.split .leaf (.split .leaf (.split .leaf (.split .leaf .leaf)))) .leaf) .leaf) .leaf)) .leaf)⟩]
}

private def hpBx4 : Claim4BoxCert := {
  rLo := ⟨87, 125⟩
  rHi := ⟨7, 10⟩
  nu := ⟨148117, 5000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨4419151, 10000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := []
  segs := [⟨0, 1, 1, (.split (.split .leaf (.split (.split (.split .leaf (.split (.split (.split .leaf .leaf) .leaf) .leaf)) .leaf) .leaf)) .leaf)⟩]
}

private def hpBx5 : Claim4BoxCert := {
  rLo := ⟨7, 10⟩
  rHi := ⟨177, 250⟩
  nu := ⟨157169, 5000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨4482657, 10000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := []
  segs := [⟨0, 1, 1, (.split (.split .leaf (.split (.split (.split .leaf (.split (.split (.split .leaf (.split .leaf .leaf)) .leaf) .leaf)) .leaf) .leaf)) .leaf)⟩]
}

private def hpBx6 : Claim4BoxCert := {
  rLo := ⟨177, 250⟩
  rHi := ⟨179, 250⟩
  nu := ⟨41683, 1250⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨2274099, 5000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := []
  segs := [⟨0, 1, 1, (.split (.split .leaf (.split (.split (.split .leaf (.split (.split .leaf (.split .leaf (.split .leaf .leaf))) .leaf)) .leaf) .leaf)) .leaf)⟩]
}

private def hpBx7 : Claim4BoxCert := {
  rLo := ⟨179, 250⟩
  rHi := ⟨181, 250⟩
  nu := ⟨353669, 10000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨4615849, 10000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := []
  segs := [⟨0, 1, 1, (.split (.split .leaf (.split (.split (.split .leaf (.split .leaf (.split (.split .leaf (.split .leaf .leaf)) .leaf))) .leaf) .leaf)) .leaf)⟩]
}

private def hpBx8 : Claim4BoxCert := {
  rLo := ⟨181, 250⟩
  rHi := ⟨183, 250⟩
  nu := ⟨187507, 5000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨937139, 2000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := []
  segs := [⟨0, 1, 1, (.split (.split .leaf (.split (.split (.split .leaf (.split .leaf (.split .leaf (.split .leaf .leaf)))) .leaf) .leaf)) .leaf)⟩]
}

private def hpBx9 : Claim4BoxCert := {
  rLo := ⟨183, 250⟩
  rHi := ⟨37, 50⟩
  nu := ⟨198781, 5000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨2378911, 5000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := []
  segs := [⟨0, 1, 1, (.split (.split .leaf (.split (.split .leaf (.split (.split (.split (.split (.split .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) .leaf)) .leaf)⟩]
}

private def hpBx10 : Claim4BoxCert := {
  rLo := ⟨37, 50⟩
  rHi := ⟨187, 250⟩
  nu := ⟨52673, 1250⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨60404, 125⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := []
  segs := [⟨0, 1, 1, (.split (.split .leaf (.split (.split .leaf (.split (.split (.split .leaf (.split (.split .leaf .leaf) .leaf)) .leaf) .leaf)) .leaf)) .leaf)⟩]
}

private def hpBx11 : Claim4BoxCert := {
  rLo := ⟨187, 250⟩
  rHi := ⟨189, 250⟩
  nu := ⟨8931, 200⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨4909283, 10000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := []
  segs := [⟨0, 1, 1, (.split (.split .leaf (.split (.split .leaf (.split (.split .leaf (.split (.split (.split .leaf .leaf) .leaf) .leaf)) .leaf)) .leaf)) .leaf)⟩]
}

private def hpBx12 : Claim4BoxCert := {
  rLo := ⟨189, 250⟩
  rHi := ⟨191, 250⟩
  nu := ⟨473139, 10000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨4988811, 10000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := []
  segs := [⟨0, 1, 1, (.split (.split .leaf (.split (.split .leaf (.split (.split .leaf (.split .leaf (.split (.split .leaf .leaf) .leaf))) .leaf)) .leaf)) .leaf)⟩]
}

private def hpBx13 : Claim4BoxCert := {
  rLo := ⟨191, 250⟩
  rHi := ⟨193, 250⟩
  nu := ⟨31327, 625⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨507101, 1000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := []
  segs := [⟨0, 1, 1, (.split (.split .leaf (.split (.split .leaf (.split .leaf (.split (.split (.split (.split .leaf .leaf) .leaf) .leaf) .leaf))) .leaf)) .leaf)⟩]
}

private def hpBx14 : Claim4BoxCert := {
  rLo := ⟨193, 250⟩
  rHi := ⟨39, 50⟩
  nu := ⟨132729, 2500⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨1288997, 2500⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := []
  segs := [⟨0, 1, 1, (.split (.split .leaf (.split (.split .leaf (.split .leaf (.split (.split .leaf (.split (.split .leaf .leaf) .leaf)) .leaf))) .leaf)) .leaf)⟩]
}

private def hpBx15 : Claim4BoxCert := {
  rLo := ⟨39, 50⟩
  rHi := ⟨197, 250⟩
  nu := ⟨140571, 2500⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨2621931, 5000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := []
  segs := [⟨0, 1, 1, (.split (.split .leaf (.split (.split .leaf (.split .leaf (.split .leaf (.split (.split (.split .leaf .leaf) .leaf) .leaf)))) .leaf)) .leaf)⟩]
}

private def hpBx16 : Claim4BoxCert := {
  rLo := ⟨197, 250⟩
  rHi := ⟨199, 250⟩
  nu := ⟨297717, 5000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨5334751, 10000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := []
  segs := [⟨0, 1, 1, (.split (.split .leaf (.split (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split (.split .leaf .leaf) .leaf))))) .leaf)) .leaf)⟩]
}

private def hpBx17 : Claim4BoxCert := {
  rLo := ⟨199, 250⟩
  rHi := ⟨201, 250⟩
  nu := ⟨63047, 1000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨5428783, 10000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := []
  segs := [⟨0, 1, 1, (.split (.split .leaf (.split .leaf (.split (.split (.split (.split (.split (.split .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf))) .leaf)⟩]
}

private def hpBx18 : Claim4BoxCert := {
  rLo := ⟨201, 250⟩
  rHi := ⟨1293, 1600⟩
  nu := ⟨649309, 10000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨5478541, 10000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := []
  segs := [⟨0, 1, 1, (.split (.split .leaf (.split .leaf (.split (.split (.split (.split (.split .leaf (.split .leaf .leaf)) .leaf) .leaf) .leaf) .leaf))) .leaf)⟩]
}

private def hpBx19 : Claim4BoxCert := {
  rLo := ⟨1293, 1600⟩
  rHi := ⟨10551, 12800⟩
  nu := ⟨728649, 10000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨2841193, 5000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := []
  segs := [⟨0, 1, 1, (.split (.split .leaf (.split .leaf (.split (.split (.split .leaf .leaf) .leaf) .leaf))) .leaf)⟩]
}

private def hpBx20 : Claim4BoxCert := {
  rLo := ⟨10551, 12800⟩
  rHi := ⟨5379, 6400⟩
  nu := ⟨817401, 10000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨5901151, 10000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := []
  segs := [⟨0, 1, 1, (.split (.split .leaf (.split .leaf (.split (.split .leaf (.split .leaf .leaf)) .leaf))) .leaf)⟩]
}

private def hpBx21 : Claim4BoxCert := {
  rLo := ⟨5379, 6400⟩
  rHi := ⟨2193, 2560⟩
  nu := ⟨2292, 25⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨3068097, 5000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := []
  segs := [⟨0, 1, 1, (.split (.split .leaf (.split .leaf (.split (.split .leaf (.split .leaf .leaf)) .leaf))) .leaf)⟩]
}

private def hpBx22 : Claim4BoxCert := {
  rLo := ⟨2193, 2560⟩
  rHi := ⟨2793, 3200⟩
  nu := ⟨257049, 2500⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨6389027, 10000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := []
  segs := [⟨0, 1, 1, (.split (.split .leaf (.split .leaf (.split .leaf (.split (.split .leaf .leaf) .leaf)))) .leaf)⟩]
}

private def hpBx23 : Claim4BoxCert := {
  rLo := ⟨2793, 3200⟩
  rHi := ⟨22551, 25600⟩
  nu := ⟨217773, 2000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨6522631, 10000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := []
  segs := [⟨0, 1, 1, (.split (.split .leaf (.split .leaf (.split .leaf (.split (.split .leaf .leaf) .leaf)))) .leaf)⟩]
}

private def hpBx24 : Claim4BoxCert := {
  rLo := ⟨22551, 25600⟩
  rHi := ⟨11379, 12800⟩
  nu := ⟨576563, 5000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨266453, 400⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := []
  segs := [⟨0, 1, 1, (.split (.split .leaf (.split .leaf (.split .leaf (.split .leaf .leaf)))) .leaf)⟩]
}

private def hpBx25 : Claim4BoxCert := {
  rLo := ⟨11379, 12800⟩
  rHi := ⟨4593, 5120⟩
  nu := ⟨244241, 2000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨136107, 200⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := []
  segs := [⟨0, 1, 1, (.split (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf .leaf))))) .leaf)⟩]
}

private def hpBx26 : Claim4BoxCert := {
  rLo := ⟨4593, 5120⟩
  rHi := ⟨5793, 6400⟩
  nu := ⟨258669, 2000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨3477479, 5000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := []
  segs := [⟨0, 1, 1, (.split (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf .leaf))))) .leaf)⟩]
}

private def hpBx27 : Claim4BoxCert := {
  rLo := ⟨5793, 6400⟩
  rHi := ⟨23379, 25600⟩
  nu := ⟨684901, 5000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨1422083, 2000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := []
  segs := [⟨0, 1, 1, (.split (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf .leaf))))) .leaf)⟩]
}

private def hpBx28 : Claim4BoxCert := {
  rLo := ⟨23379, 25600⟩
  rHi := ⟨11793, 12800⟩
  nu := ⟨290171, 2000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨7272003, 10000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := []
  segs := [⟨0, 1, 1, (.split .leaf (.split (.split (.split (.split (.split .leaf .leaf) .leaf) .leaf) .leaf) .leaf))⟩]
}

private def hpBx29 : Claim4BoxCert := {
  rLo := ⟨11793, 12800⟩
  rHi := ⟨23793, 25600⟩
  nu := ⟨768399, 5000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨7440021, 10000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := []
  segs := [⟨0, 1, 1, (.split .leaf (.split (.split (.split (.split (.split .leaf .leaf) .leaf) .leaf) .leaf) .leaf))⟩]
}

private def hpBx30 : Claim4BoxCert := {
  rLo := ⟨23793, 25600⟩
  rHi := ⟨15, 16⟩
  nu := ⟨406987, 2500⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨3807391, 5000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := []
  segs := [⟨0, 1, 1, (.split .leaf (.split (.split (.split (.split (.split .leaf .leaf) .leaf) .leaf) .leaf) .leaf))⟩]
}

private def hpBx31 : Claim4BoxCert := {
  rLo := ⟨15, 16⟩
  rHi := ⟨3021, 3200⟩
  nu := ⟨85307, 500⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨38809, 50⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := []
  segs := [⟨0, 1, 1, (.split .leaf (.split (.split (.split (.split .leaf .leaf) .leaf) .leaf) .leaf))⟩]
}

private def hpBx32 : Claim4BoxCert := {
  rLo := ⟨3021, 3200⟩
  rHi := ⟨1521, 1600⟩
  nu := ⟨89401, 500⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨791367, 1000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := []
  segs := [⟨0, 1, 1, (.split .leaf (.split (.split (.split (.split .leaf .leaf) .leaf) .leaf) .leaf))⟩]
}

private def hpBx33 : Claim4BoxCert := {
  rLo := ⟨1521, 1600⟩
  rHi := ⟨3063, 3200⟩
  nu := ⟨37479, 200⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨403529, 500⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := []
  segs := [⟨0, 1, 1, (.split .leaf (.split (.split (.split (.split .leaf .leaf) .leaf) .leaf) .leaf))⟩]
}

private def hpBx34 : Claim4BoxCert := {
  rLo := ⟨3063, 3200⟩
  rHi := ⟨771, 800⟩
  nu := ⟨39283, 200⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨411637, 500⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := []
  segs := [⟨0, 1, 1, (.split .leaf (.split (.split (.split .leaf .leaf) .leaf) .leaf))⟩]
}

private def hpBx35 : Claim4BoxCert := {
  rLo := ⟨771, 800⟩
  rHi := ⟨6189, 6400⟩
  nu := ⟨50273, 250⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨166317, 200⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := []
  segs := [⟨0, 1, 1, (.split .leaf (.split (.split (.split .leaf .leaf) .leaf) .leaf))⟩]
}

private def hpBx36 : Claim4BoxCert := {
  rLo := ⟨6189, 6400⟩
  rHi := ⟨621, 640⟩
  nu := ⟨51471, 250⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨210009, 250⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := []
  segs := [⟨0, 1, 1, (.split .leaf (.split (.split (.split .leaf (.split .leaf .leaf)) .leaf) .leaf))⟩]
}

private def hpBx37 : Claim4BoxCert := {
  rLo := ⟨621, 640⟩
  rHi := ⟨6231, 6400⟩
  nu := ⟨105397, 500⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨848629, 1000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := []
  segs := [⟨0, 1, 1, (.split .leaf (.split (.split (.split .leaf (.split .leaf .leaf)) .leaf) .leaf))⟩]
}

private def hpBx38 : Claim4BoxCert := {
  rLo := ⟨6231, 6400⟩
  rHi := ⟨1563, 1600⟩
  nu := ⟨107913, 500⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨428683, 500⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := []
  segs := [⟨0, 1, 1, (.split .leaf (.split (.split (.split .leaf (.split .leaf .leaf)) .leaf) .leaf))⟩]
}

private def hpBx39 : Claim4BoxCert := {
  rLo := ⟨1563, 1600⟩
  rHi := ⟨6273, 6400⟩
  nu := ⟨110491, 500⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨216563, 250⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := []
  segs := [⟨0, 1, 1, (.split .leaf (.split (.split (.split .leaf (.split .leaf .leaf)) .leaf) .leaf))⟩]
}

private def hpBx40 : Claim4BoxCert := {
  rLo := ⟨6273, 6400⟩
  rHi := ⟨3147, 3200⟩
  nu := ⟨226267, 1000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨875289, 1000⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := []
  segs := [⟨0, 1, 1, (.split .leaf (.split (.split (.split .leaf (.split .leaf .leaf)) .leaf) .leaf))⟩]
}

private def hpBx41 : Claim4BoxCert := {
  rLo := ⟨3147, 3200⟩
  rHi := ⟨12609, 12800⟩
  nu := ⟨114479, 500⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨175973, 200⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := []
  segs := [⟨0, 1, 1, (.split .leaf (.split (.split (.split .leaf (.split .leaf .leaf)) .leaf) .leaf))⟩]
}

private def hpBx42 : Claim4BoxCert := {
  rLo := ⟨12609, 12800⟩
  rHi := ⟨1263, 1280⟩
  nu := ⟨231683, 1000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨22112, 25⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := []
  segs := [⟨0, 1, 1, (.split .leaf (.split (.split (.split .leaf (.split .leaf .leaf)) .leaf) .leaf))⟩]
}

private def hpBx43 : Claim4BoxCert := {
  rLo := ⟨1263, 1280⟩
  rHi := ⟨12651, 12800⟩
  nu := ⟨234441, 1000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨444567, 500⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := []
  segs := [⟨0, 1, 1, (.split .leaf (.split (.split (.split .leaf (.split .leaf .leaf)) .leaf) .leaf))⟩]
}

private def hpBx44 : Claim4BoxCert := {
  rLo := ⟨12651, 12800⟩
  rHi := ⟨99, 100⟩
  nu := ⟨237233, 1000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨223457, 250⟩
  cU4 := ⟨0, 1⟩
  cU6 := ⟨0, 1⟩
  lorenz := []
  segs := [⟨0, 1, 1, (.split .leaf (.split (.split (.split .leaf (.split .leaf .leaf)) .leaf) .leaf))⟩]
}

def highPureBoxes : List Claim4BoxCert :=
  [hpBx0, hpBx1, hpBx2, hpBx3, hpBx4, hpBx5, hpBx6, hpBx7, hpBx8, hpBx9, hpBx10, hpBx11, hpBx12, hpBx13, hpBx14, hpBx15, hpBx16, hpBx17, hpBx18, hpBx19, hpBx20, hpBx21, hpBx22, hpBx23, hpBx24, hpBx25, hpBx26, hpBx27, hpBx28, hpBx29, hpBx30, hpBx31, hpBx32, hpBx33, hpBx34, hpBx35, hpBx36, hpBx37, hpBx38, hpBx39, hpBx40, hpBx41, hpBx42, hpBx43, hpBx44]

theorem highPure_ok : checkClaim4Band ⟨17, 25⟩ ⟨99, 100⟩ highPureBoxes = true := by decide +kernel

end YuQ9.Exterior.Claim4ScalarDataHighPure
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

namespace YuQ9.Exterior.Claim4ScalarDataLow

open YuQ9.Ell.PolySOSEval YuQ9.Exterior.Claim4ScalarEval

private def lowBx0 : Claim4BoxCert := {
  rLo := ⟨3, 20⟩
  rHi := ⟨7, 40⟩
  nu := ⟨47, 5000⟩
  cU2 := ⟨164941, 5000⟩
  cDiff := ⟨19247, 5000⟩
  cU4 := ⟨1206993, 10000⟩
  cU6 := ⟨975767, 10000⟩
  lorenz := []
  segs := [⟨0, 1, 1, (.split .leaf .leaf)⟩]
}

private def lowBx1 : Claim4BoxCert := {
  rLo := ⟨7, 40⟩
  rHi := ⟨1, 5⟩
  nu := ⟨201, 10000⟩
  cU2 := ⟨295257, 10000⟩
  cDiff := ⟨8461, 1000⟩
  cU4 := ⟨73338, 625⟩
  cU6 := ⟨24999, 250⟩
  lorenz := []
  segs := [⟨0, 1, 1, (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) .leaf))⟩]
}

private def lowBx2 : Claim4BoxCert := {
  rLo := ⟨1, 5⟩
  rHi := ⟨17, 80⟩
  nu := ⟨537, 5000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨477007, 10000⟩
  cU4 := ⟨217589, 2500⟩
  cU6 := ⟨1316869, 10000⟩
  lorenz := []
  segs := [⟨0, 1, 1, (.split (.split (.split .leaf .leaf) .leaf) (.split (.split .leaf (.split .leaf .leaf)) .leaf))⟩]
}

private def lowBx3 : Claim4BoxCert := {
  rLo := ⟨17, 80⟩
  rHi := ⟨9, 40⟩
  nu := ⟨649, 5000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨60543, 1250⟩
  cU4 := ⟨898631, 10000⟩
  cU6 := ⟨1239091, 10000⟩
  lorenz := []
  segs := [⟨0, 1, 1, (.split (.split (.split .leaf .leaf) .leaf) (.split (.split .leaf (.split .leaf .leaf)) .leaf))⟩]
}

private def lowBx4 : Claim4BoxCert := {
  rLo := ⟨9, 40⟩
  rHi := ⟨37, 160⟩
  nu := ⟨1419, 10000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨97769, 2000⟩
  cU4 := ⟨22699, 250⟩
  cU6 := ⟨75749, 625⟩
  lorenz := []
  segs := [⟨0, 1, 1, (.split (.split (.split .leaf .leaf) .leaf) (.split (.split .leaf (.split .leaf .leaf)) .leaf))⟩]
}

private def lowBx5 : Claim4BoxCert := {
  rLo := ⟨37, 160⟩
  rHi := ⟨19, 80⟩
  nu := ⟨97, 625⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨30796, 625⟩
  cU4 := ⟨917971, 10000⟩
  cU6 := ⟨59407, 500⟩
  lorenz := []
  segs := [⟨0, 1, 1, (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf (.split .leaf .leaf)))⟩]
}

private def lowBx6 : Claim4BoxCert := {
  rLo := ⟨19, 80⟩
  rHi := ⟨39, 160⟩
  nu := ⟨847, 5000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨248363, 5000⟩
  cU4 := ⟨463203, 5000⟩
  cU6 := ⟨233769, 2000⟩
  lorenz := []
  segs := [⟨0, 1, 1, (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf (.split (.split .leaf .leaf) .leaf)))⟩]
}

private def lowBx7 : Claim4BoxCert := {
  rLo := ⟨39, 160⟩
  rHi := ⟨79, 320⟩
  nu := ⟨1767, 10000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨249563, 5000⟩
  cU4 := ⟨928973, 10000⟩
  cU6 := ⟨29039, 250⟩
  lorenz := []
  segs := [⟨0, 1, 1, (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf (.split (.split .leaf .leaf) .leaf)))⟩]
}

private def lowBx8 : Claim4BoxCert := {
  rLo := ⟨79, 320⟩
  rHi := ⟨159, 640⟩
  nu := ⟨903, 5000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨24999, 500⟩
  cU4 := ⟨930953, 10000⟩
  cU6 := ⟨231547, 2000⟩
  lorenz := []
  segs := [⟨0, 1, 1, (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf (.split (.split .leaf .leaf) .leaf)))⟩]
}

private def lowBx9 : Claim4BoxCert := {
  rLo := ⟨159, 640⟩
  rHi := ⟨1, 4⟩
  nu := ⟨1847, 10000⟩
  cU2 := ⟨0, 1⟩
  cDiff := ⟨100167, 2000⟩
  cU4 := ⟨233247, 2500⟩
  cU6 := ⟨144239, 1250⟩
  lorenz := []
  segs := [⟨0, 1, 1, (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf (.split (.split .leaf .leaf) .leaf)))⟩]
}

def lowBandBoxes : List Claim4BoxCert :=
  [lowBx0, lowBx1, lowBx2, lowBx3, lowBx4, lowBx5, lowBx6, lowBx7, lowBx8, lowBx9]

theorem lowBand_ok : checkClaim4Band ⟨3, 20⟩ ⟨1, 4⟩ lowBandBoxes = true := by decide +kernel

end YuQ9.Exterior.Claim4ScalarDataLow


