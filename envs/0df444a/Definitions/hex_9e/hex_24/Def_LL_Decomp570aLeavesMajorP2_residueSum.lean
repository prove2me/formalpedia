-- Prove2me | Definitions.hex_9e.hex_24.Def_LL_Decomp570aLeavesMajorP2_residueSum
-- name    : LL_Decomp570aLeavesMajorP2_residueSum
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-11-30T11:42:27.566494+00:00
-- url     : https://prove2.me/theorems/9e24e69e-75a8-5503-adb9-14b56c07d440
-- title:
--   Reduced residue exponential sum
-- statement:
--   For natural numbers $q,a,d$, $C_d(q,a)=\sum_{1\le m\le q,\ \gcd(m,q)=1} e(a m^d/q)$.

import Mathlib
import Definitions.hex_5e.hex_bc.Def_LL_Decomp570aLeavesMajorP2_e

namespace LL_Decomp570aLeavesMajorP2

noncomputable section

open Finset Real MeasureTheory Filter Topology

noncomputable def residueSum (q a d : ℕ) : ℂ :=
  ∑ m ∈ (Finset.Icc 1 q).filter (fun m => Nat.Coprime m q),
    e ((a : ℝ) * (m : ℝ) ^ d / q)

end

end LL_Decomp570aLeavesMajorP2


