-- Prove2me | solution 1 for SoberonConvexBody.ShellBounds.radial_symmDiff_norm_bounds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:52:07.158984+00:00
-- url     : https://prove2.me/submissions/3fd37f4d-30a7-45e8-aba1-84d6d2ab743f

import Definitions.hex_55.hex_39.Def_SoberonConvexBody_GeometryCore
import Definitions.hex_f1.hex_2e.Def_SoberonConvexBody_SphereBounds
import Definitions.hex_a9.hex_ca.Def_SoberonConvexBody_ShellBounds
import Theorems.hex_24.hex_17.Thm_SoberonConvexBody_ShellBounds_radial_symmDiff_band

set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators
open SoberonConvexBody.ShellBounds
open SphereGeometry
namespace SoberonConvexBody.ShellBounds
theorem _root_.solution (tau eps B : Real) (hB : 0 < B)
    (hsmall : |eps| * B ≤ 1/2)
    (hbound : forall u : E4, norm u = 1 -> |angularPerturbation tau u| ≤ B)
    {x : E4} (hx : x ∈ symmDiff (radialSet tau eps) (Metric.closedBall (0 : E4) 1)) :
    (1/2 : Real) < norm x ∧ norm x ≤ 2 := by
  have h := radial_symmDiff_band tau eps B hB hbound hx
  constructor
  · by_contra! hn
    have hp := pow_le_pow_left₀ (norm_nonneg x) hn 4
    norm_num at hp
    linarith [h.1]
  · apply (pow_le_pow_iff_left₀ (norm_nonneg x) (by norm_num : (0 : Real) ≤ 2)
      (by norm_num : (4 : Nat) ≠ 0)).mp
    norm_num
    linarith [h.2]
end SoberonConvexBody.ShellBounds
