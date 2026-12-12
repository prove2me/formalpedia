-- Prove2me | Definitions.hex_b4.hex_0b.Def_YuHalf_Cert_Data_C2_B0d_Base
-- name    : YuHalf_Cert_Data_C2_B0d_Base
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-12T08:07:30.689242+00:00
-- url     : https://prove2.me/theorems/b40b5fbc-4884-5503-88ea-08f030cd9392

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import Definitions.hex_12.hex_ae.Def_YuHalf_Cert_Check2Eval

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval

def bandC2_B0d : BandSpec :=
  { name := "B0d"
    dLo  := ⟨15, 100000⟩
    dHi  := ⟨3, 10000⟩
    al   := ⟨808, 1000⟩
    mu   := ⟨8159, 10000⟩
    lam  := ⟨830, 1000⟩ }

abbrev fn2_B0d := checkReg2Leaf bandC2_B0d.al.toB bandC2_B0d.mu.toB bandC2_B0d.lam.toB
  (B.add B.one (B.mul B.two (B.sqrt (B.mul bandC2_B0d.al.toB (B.sub B.one bandC2_B0d.al.toB)))))
abbrev fn3a_B0d := checkReg3aQuadLeaf bandC2_B0d.al.toB bandC2_B0d.mu.toB bandC2_B0d.lam.toB
abbrev fn3b_B0d := fun p0a p0b va vb (_ _ : B) tag =>
  checkReg3bQuadLeaf bandC2_B0d.al.toB bandC2_B0d.mu.toB p0a p0b va vb bandC2_B0d.dLo.toB.lowerBall bandC2_B0d.dHi.toB.upperBall tag
abbrev fn3c_B0d := checkReg3cLeaf bandC2_B0d.al.toB bandC2_B0d.mu.toB bandC2_B0d.lam.toB
abbrev fn4a_B0d := checkReg4aLeaf bandC2_B0d.al.toB bandC2_B0d.mu.toB
abbrev fn4b_B0d := checkReg4bLeaf bandC2_B0d.al.toB bandC2_B0d.mu.toB bandC2_B0d.lam.toB

end YuHalf.Cert.Data


