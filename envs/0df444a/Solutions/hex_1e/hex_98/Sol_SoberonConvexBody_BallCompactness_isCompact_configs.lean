-- Prove2me | solution 1 for SoberonConvexBody.BallCompactness.isCompact_configs
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:05:42.928873+00:00
-- url     : https://prove2.me/submissions/a9d21e49-ee29-4db9-8890-f3bdeebcd419

import Definitions.hex_1f.hex_12.Def_SoberonConvexBody_BallReflection
import Definitions.hex_88.hex_cd.Def_SoberonConvexBody_BallCompactness

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallCompactness
open Set MeasureTheory Filter
open scoped BigOperators Topology
open Tensors SphereGeometry BallLocal BallReflection
namespace SoberonConvexBody.BallCompactness
theorem _root_.solution : IsCompact compactConfigs := by
  exact (isCompact_univ_pi (fun _ : Fin 4 => isCompact_sphere (0 : E4) 1)).prod
    (isCompact_univ_pi (fun _ : Fin 4 => isCompact_Icc))
end SoberonConvexBody.BallCompactness
