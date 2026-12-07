-- Prove2me | Definitions.hex_0c.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_JPolyLeading
-- name    : GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_JPolyLeading
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:03:16.657116+00:00
-- url     : https://prove2.me/theorems/0c98e7fd-d9b7-58d0-9991-0731d01bb918
-- title:
--   JPoly Leading
-- statement:
--   Definitions and structural lemmas for JPoly Leading, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/JPolyLeading.lean

import Mathlib
import Definitions.hex_ed.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_HeckeRatios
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
open UpperHalfPlane ModularForm GroundTheory.Global.Elliptic Polynomial Filter Topology
noncomputable section
def JPolyLeading.Statement : Prop :=
  ∀ Q : ℤ[X], Tendsto (fun τ : ℍ ↦ Function.Periodic.qParam 1 τ ^ Q.natDegree * aeval (modularJ τ) Q)
    atImInfty (𝓝 (Q.leadingCoeff : ℂ))
end
end GroundTheory.Heights₂.Heights.ChowlaSelberg


