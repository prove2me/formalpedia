-- Prove2me | Definitions.hex_b5.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_HeckeRatioHolo
-- name    : GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_HeckeRatioHolo
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:04:11.932482+00:00
-- url     : https://prove2.me/theorems/b57a1b1b-796e-58b2-978f-92a8e7df41f6
-- title:
--   Hecke Ratio Holo
-- statement:
--   Definitions and structural lemmas for Hecke Ratio Holo, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/HeckeRatioHolo.lean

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
open PowerSeries
open scoped Real
noncomputable section
open UpperHalfPlane
open scoped Manifold
def HeckeRatioHolo.Statement : Prop :=
  ∀ (n : ℕ+) (k : ℕ), MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ : ℍ ↦ (heckeRatios n τ).esymm k)
end
end GroundTheory.Heights₂.Heights.ChowlaSelberg


