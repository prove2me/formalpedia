-- Prove2me | Definitions.hex_4e.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_HeckeRatioPoleOrders
-- name    : GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_HeckeRatioPoleOrders
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:03:29.351481+00:00
-- url     : https://prove2.me/theorems/4ec94b0b-683e-57e6-a3a6-17fbed6d5d6e
-- title:
--   Hecke Ratio Pole Orders
-- statement:
--   Definitions and structural lemmas for Hecke Ratio Pole Orders, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/HeckeRatioPoleOrders.lean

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
open UpperHalfPlane ModularForm GroundTheory.Global.Elliptic Filter Topology
noncomputable section
def HeckeRatioPoleOrders.Statement : Prop :=
  ∀ (p : ℕ) (hp : p.Prime), Odd p →
    (∀ k < p, Tendsto (fun τ : ℍ ↦
      Function.Periodic.qParam 1 τ ^ (p - 1) * (heckeRatios ⟨p, hp.pos⟩ τ).esymm k) atImInfty (𝓝 0)) ∧
    Tendsto (fun τ : ℍ ↦
      Function.Periodic.qParam 1 τ ^ (p - 1) * (heckeRatios ⟨p, hp.pos⟩ τ).esymm p) atImInfty (𝓝 1) ∧
    Tendsto (fun τ : ℍ ↦ (heckeRatios ⟨p, hp.pos⟩ τ).esymm (p + 1)) atImInfty (𝓝 ((p : ℂ) ^ 12))
end
end GroundTheory.Heights₂.Heights.ChowlaSelberg


