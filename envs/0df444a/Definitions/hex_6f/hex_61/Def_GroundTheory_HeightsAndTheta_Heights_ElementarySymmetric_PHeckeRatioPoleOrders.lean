-- Prove2me | Definitions.hex_6f.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PHeckeRatioPoleOrders
-- name    : GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PHeckeRatioPoleOrders
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:07:11.289439+00:00
-- url     : https://prove2.me/theorems/6f61e140-09be-5de7-b142-5809816df1b0
-- title:
--   PHecke Ratio Pole Orders
-- statement:
--   Definitions and structural lemmas for PHecke Ratio Pole Orders, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PHeckeRatioPoleOrders.lean

import Mathlib
import Definitions.hex_4e.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_HeckeRatioPoleOrders
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.ChowlaSelberg
open UpperHalfPlane Filter Topology Complex
open scoped Real
noncomputable section
namespace HeckeRatioPoleOrders
def unitPart (z : ℍ) : ℂ := ModularForm.discriminant z / Function.Periodic.qParam 1 z
end HeckeRatioPoleOrders
end
end GroundTheory.Heights₂.Heights.ChowlaSelberg


