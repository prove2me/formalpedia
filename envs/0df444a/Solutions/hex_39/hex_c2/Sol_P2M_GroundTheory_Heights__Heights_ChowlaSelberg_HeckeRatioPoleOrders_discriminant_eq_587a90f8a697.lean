-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioPoleOrders_discriminant_eq_587a90f8a697
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:18:54.189012+00:00
-- url     : https://prove2.me/submissions/03541eff-bac0-48ae-8605-047cced5cc20

import Mathlib
import Definitions.hex_4e.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_HeckeRatioPoleOrders
import Definitions.hex_6f.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PHeckeRatioPoleOrders

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open UpperHalfPlane Filter Topology Complex
open scoped Real
noncomputable section
open GroundTheory.Heights₂.Heights.ChowlaSelberg.HeckeRatioPoleOrders
namespace GroundTheory.Heights₂.Heights.ChowlaSelberg.HeckeRatioPoleOrders
theorem _root_.solution (z : ℍ) :
    ModularForm.discriminant z = Function.Periodic.qParam 1 z * unitPart z := by
  rw [unitPart, mul_div_cancel₀ _ (Function.Periodic.qParam_ne_zero _)]
end GroundTheory.Heights₂.Heights.ChowlaSelberg.HeckeRatioPoleOrders
