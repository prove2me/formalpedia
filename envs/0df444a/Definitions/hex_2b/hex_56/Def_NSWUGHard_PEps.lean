-- Prove2me | Definitions.hex_2b.hex_56.Def_NSWUGHard_PEps
-- name    : NSWUGHard_PEps
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:58:47.515714+00:00
-- url     : https://prove2.me/theorems/2b560d09-f1dc-5ef9-9e79-b839f549b3d7
-- title:
--   Definition 3.3: the product distribution p_epsilon
-- statement:
--   $p_\varepsilon(x^1,x^2,x^3,x^4)=\prod_{i\in[R]}\eta'_\varepsilon(x^1_i,x^2_i,x^3_i,x^4_i)$ for $x^1,\dots,x^4\in\{0,1,2\}^R$: the $i$-th coordinates of the four vectors are distributed according to $\eta'_\varepsilon$, independently over $i$.
-- source:
--   Vignesh Viswanathan, Improved Hardness Results for Nash Social Welfare, Budgeted Allocation and GAP via the Unique Games Conjecture, arXiv:2605.27098v2, Definition 3.3, p. 10 (PDF 10)

import Mathlib
import Definitions.hex_77.hex_d7.Def_NSWUGHard_Eta

noncomputable section
open Classical

namespace NSWUGHard

/-- **Definition 3.3** (arXiv:2605.27098v2, p. 10): for `ε ∈ (0, 1)`, the distribution `p_ε` on
quadruples `(x¹, x², x³, x⁴)` of vectors in `{0, 1, 2}^R`,
`p_ε(x¹, x², x³, x⁴) = Π_{i∈[R]} η'_ε(x¹_i, x²_i, x³_i, x⁴_i)`; the quadruple is the function
`x : Fin 4 → (Fin R → Fin 3)`, `x t = x^{t+1}`. -/
def pEps (R : ℕ) (ε : ℝ) (x : Fin 4 → Fin R → Fin 3) : ℝ :=
  ∏ i : Fin R, etaPrime ε (fun t => x t i)

end NSWUGHard


