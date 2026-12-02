-- Prove2me | Definitions.hex_65.hex_15.Def_HKOT23Verified_HKOT23MatrixAmplification
-- name    : HKOT23Verified_HKOT23MatrixAmplification
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:46:20.406811+00:00
-- url     : https://prove2.me/theorems/6515208a-72be-51dc-9eca-a8a2be61f7cd
-- statement:
--   For finite row and column index sets $I,J$ and a complex matrix $B\in\operatorname{Mat}_{I\times J}(\mathbb C)$, define its continuous Euclidean linear map $\mathbb C^J\to\mathbb C^I$. For an additional decidable index set $K$, define the amplified matrix by
--   $$(B\otimes I_K)_{(i,a),(j,b)}=\begin{cases}B_{i,j},&a=b,\\0,&a\ne b.\end{cases}$$
--   Its row and column sets are $I\times K$ and $J\times K$, respectively.
--
--   These objects express rectangular frame maps and their identity extensions in the tensor-product norm estimates.
-- source:
--   Source-aligned local formalization: Solutions/HKOT23MatrixAmplification.lean, lines 8–37 (source module Solutions.HKOT23MatrixAmplification). BHH16, https://arxiv.org/pdf/1208.0692v4, tensor-frame estimates used in (73)–(74); HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Mathlib
section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator

namespace HKOT23.BHH

noncomputable def rectangularMatrixMap {I J : Type*} [Fintype I] [Fintype J]
    (B : Matrix I J ℂ) : EuclideanSpace ℂ J →L[ℂ] EuclideanSpace ℂ I := by
  classical
  exact B.toEuclideanLin.toContinuousLinearMap









noncomputable def amplifyMatrix {I J K : Type*} [DecidableEq K]
    (B : Matrix I J ℂ) : Matrix (I × K) (J × K) ℂ :=
  fun x y => if x.2=y.2 then B x.1 y.1 else 0





end HKOT23.BHH

end


