-- Prove2me | Definitions.hex_25.hex_06.Def_YuHalf_Cert_Data_C2_B4_Base
-- name    : YuHalf_Cert_Data_C2_B4_Base
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-12T08:29:36.17722+00:00
-- url     : https://prove2.me/theorems/25069128-f2d5-54a1-9ec2-9d2b2227dd04

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import Definitions.hex_12.hex_ae.Def_YuHalf_Cert_Check2Eval

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval

def bandC2_B4 : BandSpec :=
  { name := "B4"
    dLo  := ⟨50, 10000⟩
    dHi  := ⟨90, 10000⟩
    al   := ⟨74, 100⟩
    mu   := ⟨8624, 10000⟩
    lam  := ⟨960, 1000⟩ }

abbrev fn2_B4 := checkReg2Leaf bandC2_B4.al.toB bandC2_B4.mu.toB bandC2_B4.lam.toB
  (B.add B.one (B.mul B.two (B.sqrt (B.mul bandC2_B4.al.toB (B.sub B.one bandC2_B4.al.toB)))))
abbrev fn3a_B4 := checkReg3aSmoothLeaf bandC2_B4.al.toB bandC2_B4.mu.toB bandC2_B4.lam.toB
abbrev fn3c_B4 := checkReg3cLeaf bandC2_B4.al.toB bandC2_B4.mu.toB bandC2_B4.lam.toB
abbrev fn4a_B4 := checkReg4aLeaf bandC2_B4.al.toB bandC2_B4.mu.toB
abbrev fn4b_B4 := checkReg4bLeaf bandC2_B4.al.toB bandC2_B4.mu.toB bandC2_B4.lam.toB

end YuHalf.Cert.Data


