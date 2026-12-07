-- Prove2me | Definitions.hex_0d.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PHeckeRatioInvariant
-- name    : GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PHeckeRatioInvariant
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:07:24.117712+00:00
-- url     : https://prove2.me/theorems/0d6219f7-5abd-5e2c-af64-598b7c9ef870
-- title:
--   PHecke Ratio Invariant
-- statement:
--   Definitions and structural lemmas for PHecke Ratio Invariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PHeckeRatioInvariant.lean

import Mathlib
import Definitions.hex_34.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_HeckeRatioInvariant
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
open UpperHalfPlane ModularForm
open scoped MatrixGroups
noncomputable section
namespace HeckeRatioInvariant
def negInvMod (p j : ℕ) : ℕ := (-((j : ZMod p)⁻¹)).val
end HeckeRatioInvariant
end
end GroundTheory.Heights₂.Heights.ChowlaSelberg


