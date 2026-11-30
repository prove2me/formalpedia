-- Prove2me | solution 1 for HumanVerification.CauchyCrofton.nearestPoint_spec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:57:12.523129+00:00
-- url     : https://prove2.me/submissions/aac82086-fc15-453f-826a-4188e9066b54

import Definitions.hex_94.hex_2e.Def_HumanVerification_CauchyCrofton_Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Definitions.hex_e3.hex_e5.Def_HumanVerification_CauchyCrofton_NearestProjection
import Theorems.hex_ad.hex_e6.Thm_NRR_Geometry_ConvexBody_convex
import Theorems.hex_66.hex_49.Thm_NRR_Geometry_ConvexBody_isCompact
import Theorems.hex_73.hex_b8.Thm_NRR_Geometry_ConvexBody_nonempty


set_option autoImplicit true
open Set MeasureTheory
open scoped ENNReal NNReal
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
namespace HumanVerification.CauchyCrofton
theorem _root_.solution (K : Body) (x : Point2) :
    nearestPoint K x ∈ (K : Set Point2) ∧
      ‖x - nearestPoint K x‖ =
        ⨅ y : (K : Set Point2), ‖x - (y : Point2)‖ :=
  Classical.choose_spec
    (exists_norm_eq_iInf_of_complete_convex
      K.nonempty K.isCompact.isComplete K.convex x)
end HumanVerification.CauchyCrofton
