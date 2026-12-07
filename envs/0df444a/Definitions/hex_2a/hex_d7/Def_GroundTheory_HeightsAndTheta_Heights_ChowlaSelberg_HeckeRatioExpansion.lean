-- Prove2me | Definitions.hex_2a.hex_d7.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_HeckeRatioExpansion
-- name    : GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_HeckeRatioExpansion
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:03:29.369809+00:00
-- url     : https://prove2.me/theorems/2ad7bcdc-f667-5f47-9d38-83be199926d5
-- title:
--   Hecke Ratio Expansion
-- statement:
--   Definitions and structural lemmas for Hecke Ratio Expansion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/HeckeRatioExpansion.lean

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
def HeckeRatioExpansion.Statement : Prop :=
  ∀ (p : ℕ) (hp : p.Prime) (k : ℕ),
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ : ℍ ↦ (heckeRatios ⟨p, hp.pos⟩ τ).esymm k) ∧
      HasIntegralLaurentQExpansion (fun τ : ℍ ↦ (heckeRatios ⟨p, hp.pos⟩ τ).esymm k)
end
end GroundTheory.Heights₂.Heights.ChowlaSelberg


