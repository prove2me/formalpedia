-- Prove2me | Definitions.hex_e1.hex_76.Def_HKOT23Verified_HKOT23BlockDiagonalNorm
-- name    : HKOT23Verified_HKOT23BlockDiagonalNorm
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:46:38.974275+00:00
-- url     : https://prove2.me/theorems/e17629ab-2c4d-5e42-b6e8-aacafd1f29e3
-- statement:
--   Let $I$ be a decidable block index set and let $K$ index entries within each block. For a family of complex matrices $Y_i\in\operatorname{Mat}_{K\times K}(\mathbb C)$, define
--   $$\operatorname{Diag}(Y)_{(i,a),(j,b)}=\begin{cases}(Y_i)_{a,b},&i=j,\\0,&i\ne j.\end{cases}$$
--   Thus the row and column index sets are both $I\times K$; in the finite case the matrix has $|I||K|$ rows and columns.
--
--   The definition provides the block-coordinate matrix used in control recursions and operator-norm estimates. No norm identity is asserted by this definition alone.
-- source:
--   Source-aligned local formalization: Solutions/HKOT23BlockDiagonalNorm.lean, lines 8–10 (source module Solutions.HKOT23BlockDiagonalNorm). Barenco et al., Elementary gates for quantum computation, exact universality and controlled-gate constructions, https://arxiv.org/pdf/quant-ph/9503016, block forms in controlled-gate decompositions; HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Mathlib
section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator

namespace HKOT23.BHH

noncomputable def blockDiagonalMatrix {I K : Type*} [DecidableEq I]
    (Y : I → Matrix K K ℂ) : Matrix (I × K) (I × K) ℂ :=
  fun x y => if x.1=y.1 then Y x.1 x.2 y.2 else 0





end HKOT23.BHH

end


