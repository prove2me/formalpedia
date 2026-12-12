-- Prove2me | Definitions.hex_b0.hex_a9.Def_YuHalf_Cert_Data_C2_B12_Base
-- name    : YuHalf_Cert_Data_C2_B12_Base
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-12T08:29:34.078148+00:00
-- url     : https://prove2.me/theorems/b0a99166-baec-56ba-ac6c-c5f23968a703

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import Definitions.hex_12.hex_ae.Def_YuHalf_Cert_Check2Eval

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval

def bandC2_B12 : BandSpec :=
  { name := "B12"
    dLo  := ⟨460, 10000⟩
    dHi  := ⟨485, 10000⟩
    al   := ⟨68, 100⟩
    mu   := ⟨9682, 10000⟩
    lam  := ⟨985, 1000⟩ }

abbrev fn2_B12 := checkReg2Leaf bandC2_B12.al.toB bandC2_B12.mu.toB bandC2_B12.lam.toB
  (B.add B.one (B.mul B.two (B.sqrt (B.mul bandC2_B12.al.toB (B.sub B.one bandC2_B12.al.toB)))))
abbrev fn3a_B12 := checkReg3aSmoothLeaf bandC2_B12.al.toB bandC2_B12.mu.toB bandC2_B12.lam.toB
abbrev fn3c_B12 := checkReg3cLeaf bandC2_B12.al.toB bandC2_B12.mu.toB bandC2_B12.lam.toB
abbrev fn4a_B12 := checkReg4aLeaf bandC2_B12.al.toB bandC2_B12.mu.toB
abbrev fn4b_B12 := checkReg4bLeaf bandC2_B12.al.toB bandC2_B12.mu.toB bandC2_B12.lam.toB

end YuHalf.Cert.Data


