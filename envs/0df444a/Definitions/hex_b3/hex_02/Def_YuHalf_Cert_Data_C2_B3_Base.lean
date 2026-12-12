-- Prove2me | Definitions.hex_b3.hex_02.Def_YuHalf_Cert_Data_C2_B3_Base
-- name    : YuHalf_Cert_Data_C2_B3_Base
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-12T08:29:36.120288+00:00
-- url     : https://prove2.me/theorems/b302bbf7-741b-57bb-8709-6558bd2f2b8f

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import Definitions.hex_12.hex_ae.Def_YuHalf_Cert_Check2Eval

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval

def bandC2_B3 : BandSpec :=
  { name := "B3"
    dLo  := ⟨35, 10000⟩
    dHi  := ⟨50, 10000⟩
    al   := ⟨808, 1000⟩
    mu   := ⟨8518, 10000⟩
    lam  := ⟨890, 1000⟩ }

abbrev fn2_B3 := checkReg2Leaf bandC2_B3.al.toB bandC2_B3.mu.toB bandC2_B3.lam.toB
  (B.add B.one (B.mul B.two (B.sqrt (B.mul bandC2_B3.al.toB (B.sub B.one bandC2_B3.al.toB)))))
abbrev fn3a_B3 := checkReg3aQuadLeaf bandC2_B3.al.toB bandC2_B3.mu.toB bandC2_B3.lam.toB
abbrev fn3b_B3 := fun p0a p0b va vb (_ _ : B) tag =>
  checkReg3bQuadLeaf bandC2_B3.al.toB bandC2_B3.mu.toB p0a p0b va vb bandC2_B3.dLo.toB.lowerBall bandC2_B3.dHi.toB.upperBall tag
abbrev fn3c_B3 := checkReg3cLeaf bandC2_B3.al.toB bandC2_B3.mu.toB bandC2_B3.lam.toB
abbrev fn4a_B3 := checkReg4aLeaf bandC2_B3.al.toB bandC2_B3.mu.toB
abbrev fn4b_B3 := checkReg4bLeaf bandC2_B3.al.toB bandC2_B3.mu.toB bandC2_B3.lam.toB

end YuHalf.Cert.Data


