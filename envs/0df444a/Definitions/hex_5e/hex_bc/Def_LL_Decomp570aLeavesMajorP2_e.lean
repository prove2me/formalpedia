-- Prove2me | Definitions.hex_5e.hex_bc.Def_LL_Decomp570aLeavesMajorP2_e
-- name    : LL_Decomp570aLeavesMajorP2_e
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-11-30T11:42:06.832146+00:00
-- url     : https://prove2.me/theorems/5ebc3bb6-020b-5efe-a9f9-20bba751778c
-- title:
--   The additive character e
-- statement:
--   For a real number $t$, $e(t)=\exp(2\pi i t)\in\mathbb C$.

import Mathlib

namespace LL_Decomp570aLeavesMajorP2

noncomputable section

open Finset Real MeasureTheory Filter Topology

noncomputable def e (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

end

end LL_Decomp570aLeavesMajorP2


