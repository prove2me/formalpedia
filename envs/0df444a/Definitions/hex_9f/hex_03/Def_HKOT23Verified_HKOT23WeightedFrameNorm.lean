-- Prove2me | Definitions.hex_9f.hex_03.Def_HKOT23Verified_HKOT23WeightedFrameNorm
-- name    : HKOT23Verified_HKOT23WeightedFrameNorm
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:42:17.830096+00:00
-- url     : https://prove2.me/theorems/9f0313c2-ba20-5334-9434-ac5e51dfa612
-- statement:
--   Let $B$ be a rectangular complex matrix with columns indexed by a finite set $J$, and let $Y_j$ be square matrices on a finite auxiliary index set. Define the operator-valued weighted frame matrix whose $(i,a),(i',a')$ entry is $$\sum_{j\in J}B_{i,j}\,\overline{B_{i',j}}\,(Y_j)_{a,a'}.$$ This is the matrix form of the weighted tensor-frame sum used in BHH16.
-- source:
--   HKOT23 Appendix C and its BHH16, Schur-Weyl, and exact gate-synthesis dependencies. Source-aligned local formalization: HKOT23WeightedFrameNorm.lean. https://arxiv.org/pdf/1208.0692v4

import Mathlib
section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator

namespace HKOT23.BHH

noncomputable def weightedFrameMatrix {I J K : Type*} [Fintype J]
    (B : Matrix I J ℂ) (Y : J → Matrix K K ℂ) : Matrix (I × K) (I × K) ℂ :=
  fun x y => ∑ j,(B x.1 j*star (B y.1 j))*Y j x.2 y.2













end HKOT23.BHH

end


