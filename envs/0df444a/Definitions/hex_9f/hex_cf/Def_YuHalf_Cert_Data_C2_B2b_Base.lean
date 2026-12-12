-- Prove2me | Definitions.hex_9f.hex_cf.Def_YuHalf_Cert_Data_C2_B2b_Base
-- name    : YuHalf_Cert_Data_C2_B2b_Base
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-12T08:29:35.696026+00:00
-- url     : https://prove2.me/theorems/9fcfad59-8be5-5e97-b01d-a94c6c198ddf

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import Definitions.hex_12.hex_ae.Def_YuHalf_Cert_Check2Eval

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval

def bandC2_B2b : BandSpec :=
  { name := "B2b"
    dLo  := ⟨22, 10000⟩
    dHi  := ⟨35, 10000⟩
    al   := ⟨808, 1000⟩
    mu   := ⟨8427, 10000⟩
    lam  := ⟨875, 1000⟩ }

abbrev fn2_B2b := checkReg2Leaf bandC2_B2b.al.toB bandC2_B2b.mu.toB bandC2_B2b.lam.toB
  (B.add B.one (B.mul B.two (B.sqrt (B.mul bandC2_B2b.al.toB (B.sub B.one bandC2_B2b.al.toB)))))
abbrev fn3a_B2b := checkReg3aQuadLeaf bandC2_B2b.al.toB bandC2_B2b.mu.toB bandC2_B2b.lam.toB
abbrev fn3b_B2b := fun p0a p0b va vb (_ _ : B) tag =>
  checkReg3bQuadLeaf bandC2_B2b.al.toB bandC2_B2b.mu.toB p0a p0b va vb bandC2_B2b.dLo.toB.lowerBall bandC2_B2b.dHi.toB.upperBall tag
abbrev fn3c_B2b := checkReg3cLeaf bandC2_B2b.al.toB bandC2_B2b.mu.toB bandC2_B2b.lam.toB
abbrev fn4a_B2b := checkReg4aLeaf bandC2_B2b.al.toB bandC2_B2b.mu.toB
abbrev fn4b_B2b := checkReg4bLeaf bandC2_B2b.al.toB bandC2_B2b.mu.toB bandC2_B2b.lam.toB

end YuHalf.Cert.Data


