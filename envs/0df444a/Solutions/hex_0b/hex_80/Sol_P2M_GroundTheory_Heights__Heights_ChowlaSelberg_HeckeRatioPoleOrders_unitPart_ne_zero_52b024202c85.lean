-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioPoleOrders_unitPart_ne_zero_52b024202c85
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:19:05.907634+00:00
-- url     : https://prove2.me/submissions/bd5a2659-3dd7-4e5d-8053-ebf0cd77b8a3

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
theorem _root_.solution (z : ℍ) : unitPart z ≠ 0 :=
  div_ne_zero (ModularForm.discriminant_ne_zero z) (Function.Periodic.qParam_ne_zero _)
end GroundTheory.Heights₂.Heights.ChowlaSelberg.HeckeRatioPoleOrders
