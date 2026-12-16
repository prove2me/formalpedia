-- Prove2me | Definitions.hex_cd.hex_0f.Def_CVQC_ProtocolScale
-- name    : CVQC_ProtocolScale
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T15:35:09.362063+00:00
-- url     : https://prove2.me/theorems/cd0f6847-818a-5f27-87dd-5dabb61c2f57
-- title:
--   Verifier security scale
-- statement:
--   For a security parameter $\lambda$ and target size $g$, define the scale
--
--   $$\mu(\lambda,g)=\lambda+\lceil\log_2(g+2)\rceil+1$$
--
--   used to set the verification protocol’s parameters. The logarithmic term accounts for the circuit size.
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_SecurityParameters.lean#L9-L10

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

import Mathlib.Data.Nat.Log

set_option autoImplicit false

namespace QSampVerif

/-- The security scale in Section 14, including the logarithm of the target size. -/
def protocolScale (lam g : ℕ) : ℕ := lam + Nat.clog 2 (g + 2) + 1

end QSampVerif


