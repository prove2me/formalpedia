-- Prove2me | Definitions.hex_20.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_JQExpansion
-- name    : GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_JQExpansion
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:04:08.680709+00:00
-- url     : https://prove2.me/theorems/2035bdf4-e858-57d0-853d-b81e32f3e350
-- title:
--   JQExpansion
-- statement:
--   Definitions and structural lemmas for JQExpansion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/JQExpansion.lean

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
open UpperHalfPlane ModularForm GroundTheory.Global.Elliptic
noncomputable section
def JQExpansion.Statement : Prop :=
  ∃ c : ℕ → ℤ, c 0 = 1 ∧ ∀ τ : ℍ,
    HasSum (fun n ↦ (c n : ℂ) * Function.Periodic.qParam 1 τ ^ n)
      (Function.Periodic.qParam 1 τ * modularJ τ)
end
end GroundTheory.Heights₂.Heights.ChowlaSelberg


