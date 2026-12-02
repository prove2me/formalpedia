-- Prove2me | Definitions.hex_e5.hex_93.Def_HKOT23Verified_HKOT23TensorOperatorCoordinates
-- name    : HKOT23Verified_HKOT23TensorOperatorCoordinates
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:46:57.330122+00:00
-- url     : https://prove2.me/theorems/e5932a69-cd73-5991-9b19-dd575dd77969
-- statement:
--   Let $E$ be a complex inner-product space, let $(b_i)_{i\in I}$ be an orthonormal basis indexed by a finite decidable set $I$, and let $T:E\to E$ be a continuous complex-linear operator. Define
--   $$[T]_b(i,j)=\langle b_i,Tb_j\rangle,\qquad i,j\in I.$$
--   The inner product is conjugate-linear in its first argument, so the second index labels the input basis vector and the first labels the output coordinate.
--
--   This matrix representation is the coordinate object used to compare tensor operators and matrix norms.
-- source:
--   Source-aligned local formalization: Solutions/HKOT23TensorOperatorCoordinates.lean, lines 8–12 (source module Solutions.HKOT23TensorOperatorCoordinates). BHH16, https://arxiv.org/pdf/1208.0692v4, operator-coordinate analysis for tensor frames (73)–(74); HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Mathlib
section
set_option autoImplicit false
open scoped TensorProduct Matrix.Norms.L2Operator

namespace HKOT23.BHH

noncomputable def orthonormalOperatorMatrix {E I : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [Fintype I] [DecidableEq I]
    (b : OrthonormalBasis I ℂ E) (T : E →L[ℂ] E) : Matrix I I ℂ :=
  fun i j => inner ℂ (b i) (T (b j))













end HKOT23.BHH

end


