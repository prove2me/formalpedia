-- Prove2me | Definitions.hex_78.hex_3d.Def_YuHalf_Cert_Data_C2_B1a_Base
-- name    : YuHalf_Cert_Data_C2_B1a_Base
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-12T08:29:34.174359+00:00
-- url     : https://prove2.me/theorems/783d3378-f0b6-5a87-b8a5-69d527d047ee

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import Definitions.hex_12.hex_ae.Def_YuHalf_Cert_Check2Eval

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval

def bandC2_B1a : BandSpec :=
  { name := "B1a"
    dLo  := ⟨3, 10000⟩
    dHi  := ⟨6, 10000⟩
    al   := ⟨808, 1000⟩
    mu   := ⟨8199, 10000⟩
    lam  := ⟨835, 1000⟩ }

abbrev fn2_B1a := checkReg2Leaf bandC2_B1a.al.toB bandC2_B1a.mu.toB bandC2_B1a.lam.toB
  (B.add B.one (B.mul B.two (B.sqrt (B.mul bandC2_B1a.al.toB (B.sub B.one bandC2_B1a.al.toB)))))
abbrev fn3a_B1a := checkReg3aQuadLeaf bandC2_B1a.al.toB bandC2_B1a.mu.toB bandC2_B1a.lam.toB
abbrev fn3b_B1a := fun p0a p0b va vb (_ _ : B) tag =>
  checkReg3bQuadLeaf bandC2_B1a.al.toB bandC2_B1a.mu.toB p0a p0b va vb bandC2_B1a.dLo.toB.lowerBall bandC2_B1a.dHi.toB.upperBall tag
abbrev fn3c_B1a := checkReg3cLeaf bandC2_B1a.al.toB bandC2_B1a.mu.toB bandC2_B1a.lam.toB
abbrev fn4a_B1a := checkReg4aLeaf bandC2_B1a.al.toB bandC2_B1a.mu.toB
abbrev fn4b_B1a := checkReg4bLeaf bandC2_B1a.al.toB bandC2_B1a.mu.toB bandC2_B1a.lam.toB

end YuHalf.Cert.Data


