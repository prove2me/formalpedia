-- Prove2me | Definitions.hex_5e.hex_16.Def_YuHalf_Cert_Data_C2_B10_Base
-- name    : YuHalf_Cert_Data_C2_B10_Base
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-12T08:07:30.649876+00:00
-- url     : https://prove2.me/theorems/5e16d808-2bdc-5d92-8fcb-f642a714ec8e

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import Definitions.hex_12.hex_ae.Def_YuHalf_Cert_Check2Eval

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval

def bandC2_B10 : BandSpec :=
  { name := "B10"
    dLo  := ⟨370, 10000⟩
    dHi  := ⟨420, 10000⟩
    al   := ⟨68, 100⟩
    mu   := ⟨9528, 10000⟩
    lam  := ⟨975, 1000⟩ }

abbrev fn2_B10 := checkReg2Leaf bandC2_B10.al.toB bandC2_B10.mu.toB bandC2_B10.lam.toB
  (B.add B.one (B.mul B.two (B.sqrt (B.mul bandC2_B10.al.toB (B.sub B.one bandC2_B10.al.toB)))))
abbrev fn3a_B10 := checkReg3aSmoothLeaf bandC2_B10.al.toB bandC2_B10.mu.toB bandC2_B10.lam.toB
abbrev fn3c_B10 := checkReg3cLeaf bandC2_B10.al.toB bandC2_B10.mu.toB bandC2_B10.lam.toB
abbrev fn4a_B10 := checkReg4aLeaf bandC2_B10.al.toB bandC2_B10.mu.toB
abbrev fn4b_B10 := checkReg4bLeaf bandC2_B10.al.toB bandC2_B10.mu.toB bandC2_B10.lam.toB

end YuHalf.Cert.Data


