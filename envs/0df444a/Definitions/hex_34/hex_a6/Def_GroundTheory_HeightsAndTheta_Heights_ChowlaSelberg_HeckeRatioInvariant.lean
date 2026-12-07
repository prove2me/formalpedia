-- Prove2me | Definitions.hex_34.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_HeckeRatioInvariant
-- name    : GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_HeckeRatioInvariant
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:03:47.35743+00:00
-- url     : https://prove2.me/theorems/34a6b466-4a47-5f9d-bdd9-2ac34e933d3d
-- title:
--   Hecke Ratio Invariant
-- statement:
--   Definitions and structural lemmas for Hecke Ratio Invariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/HeckeRatioInvariant.lean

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
def HeckeRatioInvariant.Statement : Prop :=
  ∀ (p : ℕ) (hp : p.Prime) (γ : SL(2, ℤ)) (τ : ℍ),
    heckeRatios ⟨p, hp.pos⟩ (γ • τ) = heckeRatios ⟨p, hp.pos⟩ τ
end
end GroundTheory.Heights₂.Heights.ChowlaSelberg


