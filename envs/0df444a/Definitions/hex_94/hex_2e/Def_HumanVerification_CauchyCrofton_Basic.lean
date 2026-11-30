-- Prove2me | Definitions.hex_94.hex_2e.Def_HumanVerification_CauchyCrofton_Basic
-- name    : HumanVerification_CauchyCrofton_Basic
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T14:16:49.79882+00:00
-- url     : https://prove2.me/theorems/942e5b43-90ea-5527-adf1-7cd1153cdc68
-- title:
--   Basic
-- statement:
--   Definitions and structural lemmas for Basic, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/Basic.lean

import Definitions.hex_b7.hex_be.Def_HumanVerification_InternalModel
import Definitions.hex_52.hex_0d.Def_NRR_Geometry_ConvexBody_PlanarPerimeterMonotonicity
import Definitions.hex_51.hex_fc.Def_NRR_Geometry_ConvexBody_PlanarPerimeterTransform
set_option autoImplicit true
open Set MeasureTheory
open scoped ENNReal NNReal Pointwise
noncomputable section
namespace HumanVerification.CauchyCrofton
abbrev Point2 := NRR.HumanExport.Plane
abbrev Body := NRR.Geometry.ConvexBody Point2
def hPerimeter (K : Body) : ENNReal :=
  (μH[1] : Measure Point2) (frontier (K : Set Point2))
def cPerimeter (K : Body) : ENNReal :=
  ENNReal.ofReal (NRR.Geometry.ConvexBody.perimeter K)
end HumanVerification.CauchyCrofton


