-- Prove2me | Definitions.hex_c5.hex_3d.Def_YuHalf_Cert_Data_C2_B0b_Base
-- name    : YuHalf_Cert_Data_C2_B0b_Base
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-12T08:07:29.81531+00:00
-- url     : https://prove2.me/theorems/c53d5303-57a9-5a6b-b38b-a2ea051876c0

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import Definitions.hex_12.hex_ae.Def_YuHalf_Cert_Check2Eval

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval

def bandC2_B0b : BandSpec :=
  { name := "B0b"
    dLo  := ⟨1, 100000⟩
    dHi  := ⟨5, 100000⟩
    al   := ⟨808, 1000⟩
    mu   := ⟨8086, 10000⟩
    lam  := ⟨820, 1000⟩ }

abbrev fn2_B0b := checkReg2Leaf bandC2_B0b.al.toB bandC2_B0b.mu.toB bandC2_B0b.lam.toB
  (B.add B.one (B.mul B.two (B.sqrt (B.mul bandC2_B0b.al.toB (B.sub B.one bandC2_B0b.al.toB)))))
abbrev fn3a_B0b := checkReg3aQuadLeaf bandC2_B0b.al.toB bandC2_B0b.mu.toB bandC2_B0b.lam.toB
abbrev fn3b_B0b := fun p0a p0b va vb (_ _ : B) tag =>
  checkReg3bQuadLeaf bandC2_B0b.al.toB bandC2_B0b.mu.toB p0a p0b va vb bandC2_B0b.dLo.toB.lowerBall bandC2_B0b.dHi.toB.upperBall tag
abbrev fn3c_B0b := checkReg3cLeaf bandC2_B0b.al.toB bandC2_B0b.mu.toB bandC2_B0b.lam.toB
abbrev fn4a_B0b := checkReg4aLeaf bandC2_B0b.al.toB bandC2_B0b.mu.toB
abbrev fn4b_B0b := checkReg4bLeaf bandC2_B0b.al.toB bandC2_B0b.mu.toB bandC2_B0b.lam.toB

end YuHalf.Cert.Data


