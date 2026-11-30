-- Prove2me | solution 1 for SoberonConvexBody.BallLocal.remainderConstant_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:57:37.067684+00:00
-- url     : https://prove2.me/submissions/4c965d03-7843-4ecd-8173-2a4566fb2d1a

import Definitions.hex_1a.hex_0e.Def_SoberonConvexBody_AffineBall
import Definitions.hex_23.hex_48.Def_SoberonConvexBody_ShellStability
import Definitions.hex_65.hex_d2.Def_SoberonConvexBody_BallLocal

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallLocal
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry NearIdentity Ellipsoid
namespace SoberonConvexBody.BallLocal
theorem _root_.solution : 0 < remainderConstant := by
  unfold remainderConstant
  have h : 0 ≤ sphereVolume.real Set.univ := ENNReal.toReal_nonneg
  positivity
end SoberonConvexBody.BallLocal
