-- Prove2me | Definitions.hex_cb.hex_f6.Def_LL_Decomp570aLeavesMajorP2_singularCoefficient
-- name    : LL_Decomp570aLeavesMajorP2_singularCoefficient
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-11-30T11:42:53.074487+00:00
-- url     : https://prove2.me/theorems/cbf6446e-fc22-5611-8c67-3e403a433f32
-- title:
--   The singular series coefficient A(n,q)
-- statement:
--   For an integer $n$ and a natural number $q$, $A(n,q)=\varphi(q)^{-3}\sum_{1\le a\le q,\ \gcd(a,q)=1} C_1(q,a)\,C_2(q,a)^2\,e(-an/q)$, where $\varphi$ is Euler's totient function.

import Mathlib
import Definitions.hex_5e.hex_bc.Def_LL_Decomp570aLeavesMajorP2_e
import Definitions.hex_9e.hex_24.Def_LL_Decomp570aLeavesMajorP2_residueSum

namespace LL_Decomp570aLeavesMajorP2

noncomputable section

open Finset Real MeasureTheory Filter Topology

noncomputable def singularCoefficient (n : ℤ) (q : ℕ) : ℂ :=
  (∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
    residueSum q a 1 * residueSum q a 2 ^ 2 * e (-(a : ℝ) * n / q)) /
      (Nat.totient q : ℂ) ^ 3

end

end LL_Decomp570aLeavesMajorP2


