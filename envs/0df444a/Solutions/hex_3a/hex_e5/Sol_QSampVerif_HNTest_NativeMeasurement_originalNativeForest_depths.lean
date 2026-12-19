-- Prove2me | solution 1 for QSampVerif.HNTest.NativeMeasurement.originalNativeForest_depths
-- status  : ACCEPTED   (prove)
-- author  : @ethanlee515
-- created : 2026-12-19T07:21:07.205902+00:00
-- url     : https://prove2.me/submissions/57594d16-9d00-4e9f-b92a-7a3e6381e72d

/-
MIT License

Copyright (c) 2026 Yi Lee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Definitions.hex_ca.hex_4d.Def_QSampVerif_TargetCircuit
import Definitions.hex_cd.hex_0f.Def_CVQC_ProtocolScale

set_option autoImplicit false

open QSampVerif

theorem solution (lam : ℕ) (C : TargetCircuit) :
    let μ := protocolScale lam C.encode.length
    1 ≤ Nat.clog 3 (μ^3) ∧ 0 < Nat.clog 2 (μ^3 + 2*(8*μ) + 1) := by
  let μ := protocolScale lam C.encode.length
  have hμ : 2 ≤ μ := by
    unfold μ protocolScale
    have h : 0 < Nat.clog 2 (C.encode.length + 2) := Nat.clog_pos (by decide) (by omega)
    omega
  have hEight : 8 ≤ μ^3 := Nat.pow_le_pow_left hμ 3
  have hCube : 1 < μ^3 := by omega
  exact ⟨Nat.clog_pos (by decide) hCube,Nat.clog_pos (by decide) (by omega)⟩
