-- Prove2me | Definitions.hex_fd.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_LevelOneQExpansion
-- name    : GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_LevelOneQExpansion
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:03:29.356962+00:00
-- url     : https://prove2.me/theorems/fd8818fb-2eaf-544b-9625-1fb5825de0f6
-- title:
--   Level One QExpansion
-- statement:
--   Definitions and structural lemmas for Level One QExpansion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/LevelOneQExpansion.lean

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
open UpperHalfPlane ModularForm GroundTheory.Global.Elliptic Polynomial
open scoped Real MatrixGroups Manifold
noncomputable section
def LevelOneQExpansion.Statement : Prop :=
  ∀ f : ℍ → ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f → (∀ (γ : SL(2, ℤ)) (τ : ℍ), f (γ • τ) = f τ) →
    HasIntegralLaurentQExpansion f → ∃ Q : ℤ[X], ∀ τ : ℍ, f τ = aeval (modularJ τ) Q
end
end GroundTheory.Heights₂.Heights.ChowlaSelberg


