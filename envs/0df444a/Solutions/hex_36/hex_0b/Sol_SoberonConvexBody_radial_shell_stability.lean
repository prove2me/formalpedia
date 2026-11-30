-- Prove2me | solution 1 for SoberonConvexBody.radial_shell_stability
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:07:17.414412+00:00
-- url     : https://prove2.me/submissions/4e12936c-5999-4509-b0e7-a202c6fd3b7b

import Definitions.hex_55.hex_39.Def_SoberonConvexBody_GeometryCore
import Definitions.hex_23.hex_48.Def_SoberonConvexBody_ShellStability
import Definitions.hex_72.hex_73.Def_SoberonConvexBody_RadialLocalization
import Definitions.hex_88.hex_ba.Def_SoberonConvexBody_Geometry
import Theorems.hex_07.hex_07.Thm_SoberonConvexBody_ShellBounds_high_shell_stability


set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators
namespace SoberonConvexBody
theorem _root_.solution
    (tau M : ℝ) (hM : 0 < M) :
    ∃ eps0 C : ℝ, 0 < eps0 ∧ 0 < C ∧
      ∀ eps c q,
        |eps| < eps0 → UnitCfg c → Tensors.IsONFrame q →
        (∀ i, |c.offset i| ≤ M * |eps|) →
        (∀ i, ‖c.normal i - q i‖ ≤ M * |eps|) →
        ‖(highWalsh (radialMeasure tau eps) c -
            highWalsh (volume.restrict (Metric.closedBall (0 : E4) 1)) c) -
          (highWalsh (radialMeasure tau eps) ⟨q, fun _ => 0⟩ -
            highWalsh (volume.restrict (Metric.closedBall (0 : E4) 1))
              ⟨q, fun _ => 0⟩)‖
          ≤ C * eps^2 := by
  exact ShellBounds.high_shell_stability tau M hM
end SoberonConvexBody
