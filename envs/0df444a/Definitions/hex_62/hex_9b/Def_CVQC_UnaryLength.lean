-- Prove2me | Definitions.hex_62.hex_9b.Def_CVQC_UnaryLength
-- name    : CVQC_UnaryLength
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T16:52:39.667685+00:00
-- url     : https://prove2.me/theorems/629bb736-053f-5ef4-906d-b31e3351671d
-- title:
--   Polynomial-time unary encoding of a string’s length
-- statement:
--   A finite bit string can be mapped in polynomial time to the unary encoding of its length. The transducer reads each input bit and emits one `true` bit. Induction on the input proves that its output is a string of $|w|$ true bits.
--
--   This helper is shared by the honest-source resource calculations and the first-report decoder. [Canonical LeanCVQC proof](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HonestSourceEvalBounds.lean#L16-L26). [Matching application in the first-report source](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_VerifierFirstReport.lean#L83-L93).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HonestSourceEvalBounds.lean#L16-L26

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

import Definitions.hex_49.hex_0a.Def_CVQC_Compiler_26311c596a
import Definitions.hex_26.hex_75.Def_QAlgorithms_ClassicalUnaryInput

set_option autoImplicit false

namespace QSampVerif.HonestSourceEval

open QAlgorithms QAlgorithms.Complexity

theorem unaryLength_polytime : PolyTimeComputable (fun w : Str => unary w.length) := by
  let count := StringTransducers.rewriteBits [] [] (fun _ => [true])
  have hCount : PolyTimeComputable count := StringTransducers.rewriteBits_polytime ..
  have hSize (w : Str) : count w = unary w.length := by
    induction w with
    | nil => rfl
    | cons _ w ih =>
      change true :: count w = List.replicate (w.length + 1) true
      rw [ih, List.replicate_succ]
      rfl
  simpa only [show count = fun w => unary w.length from funext hSize] using hCount

end QSampVerif.HonestSourceEval


