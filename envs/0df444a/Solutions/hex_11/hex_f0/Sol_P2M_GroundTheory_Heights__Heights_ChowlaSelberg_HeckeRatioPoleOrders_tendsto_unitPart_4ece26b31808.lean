-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioPoleOrders_tendsto_unitPart_4ece26b31808
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:18:24.051487+00:00
-- url     : https://prove2.me/submissions/09746aea-438f-45ff-8706-d8bc8901b71a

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
theorem _root_.solution : Tendsto unitPart atImInfty (𝓝 1) := by
  refine ModularForm.tendsto_atImInfty_tprod_one_sub_eta_q_pow.congr fun z ↦ ?_
  rw [unitPart, ModularForm.discriminant_eq_q_prod,
    mul_div_cancel_left₀ _ (Function.Periodic.qParam_ne_zero _)]
end GroundTheory.Heights₂.Heights.ChowlaSelberg.HeckeRatioPoleOrders
