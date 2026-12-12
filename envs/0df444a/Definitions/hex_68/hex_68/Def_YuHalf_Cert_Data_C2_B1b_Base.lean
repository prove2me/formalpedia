-- Prove2me | Definitions.hex_68.hex_68.Def_YuHalf_Cert_Data_C2_B1b_Base
-- name    : YuHalf_Cert_Data_C2_B1b_Base
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-12T08:29:35.039894+00:00
-- url     : https://prove2.me/theorems/68682958-0a96-56b7-b016-92ff562001d1

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import Definitions.hex_12.hex_ae.Def_YuHalf_Cert_Check2Eval

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval

def bandC2_B1b : BandSpec :=
  { name := "B1b"
    dLo  := ⟨6, 10000⟩
    dHi  := ⟨12, 10000⟩
    al   := ⟨808, 1000⟩
    mu   := ⟨8255, 10000⟩
    lam  := ⟨845, 1000⟩ }

abbrev fn2_B1b := checkReg2Leaf bandC2_B1b.al.toB bandC2_B1b.mu.toB bandC2_B1b.lam.toB
  (B.add B.one (B.mul B.two (B.sqrt (B.mul bandC2_B1b.al.toB (B.sub B.one bandC2_B1b.al.toB)))))
abbrev fn3a_B1b := checkReg3aQuadLeaf bandC2_B1b.al.toB bandC2_B1b.mu.toB bandC2_B1b.lam.toB
abbrev fn3b_B1b := fun p0a p0b va vb (_ _ : B) tag =>
  checkReg3bQuadLeaf bandC2_B1b.al.toB bandC2_B1b.mu.toB p0a p0b va vb bandC2_B1b.dLo.toB.lowerBall bandC2_B1b.dHi.toB.upperBall tag
abbrev fn3c_B1b := checkReg3cLeaf bandC2_B1b.al.toB bandC2_B1b.mu.toB bandC2_B1b.lam.toB
abbrev fn4a_B1b := checkReg4aLeaf bandC2_B1b.al.toB bandC2_B1b.mu.toB
abbrev fn4b_B1b := checkReg4bLeaf bandC2_B1b.al.toB bandC2_B1b.mu.toB bandC2_B1b.lam.toB

end YuHalf.Cert.Data


