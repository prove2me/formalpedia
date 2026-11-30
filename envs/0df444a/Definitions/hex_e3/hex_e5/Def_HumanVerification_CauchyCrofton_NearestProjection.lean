-- Prove2me | Definitions.hex_e3.hex_e5.Def_HumanVerification_CauchyCrofton_NearestProjection
-- name    : HumanVerification_CauchyCrofton_NearestProjection
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T14:23:07.487991+00:00
-- url     : https://prove2.me/theorems/e3e541bf-8a7d-5256-a9fc-27157f428aee
-- title:
--   Nearest Projection
-- statement:
--   Definitions and structural lemmas for Nearest Projection, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/NearestProjection.lean

import Definitions.hex_94.hex_2e.Def_HumanVerification_CauchyCrofton_Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Theorems.hex_ad.hex_e6.Thm_NRR_Geometry_ConvexBody_convex
import Theorems.hex_66.hex_49.Thm_NRR_Geometry_ConvexBody_isCompact
import Theorems.hex_73.hex_b8.Thm_NRR_Geometry_ConvexBody_nonempty

set_option autoImplicit true
open Set MeasureTheory
open scoped ENNReal NNReal
noncomputable section
namespace HumanVerification.CauchyCrofton
noncomputable def nearestPoint (K : Body) (x : Point2) : Point2 :=
  Classical.choose
    (exists_norm_eq_iInf_of_complete_convex
      K.nonempty K.isCompact.isComplete K.convex x)
end HumanVerification.CauchyCrofton


