-- Prove2me | Definitions.hex_81.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_HeckeRatioPoly
-- name    : GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_HeckeRatioPoly
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:03:20.532245+00:00
-- url     : https://prove2.me/theorems/812f4b90-4f2c-52f7-bb1a-c9c06a886b46
-- title:
--   Hecke Ratio Poly
-- statement:
--   Definitions and structural lemmas for Hecke Ratio Poly, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/HeckeRatioPoly.lean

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
noncomputable section
def HeckeRatioPoly.Statement : Prop :=
  ∀ (p : ℕ) (hp : p.Prime), Odd p → ∃ Q : ℕ → ℤ[X],
    (∀ (k : ℕ) (τ : ℍ), (heckeRatios ⟨p, hp.pos⟩ τ).esymm k = aeval (modularJ τ) (Q k)) ∧
    (∀ k < p, (Q k).natDegree < p - 1) ∧ (Q p).Monic ∧ (Q p).natDegree = p - 1 ∧
    Q (p + 1) = C ((p : ℤ) ^ 12)
end
end GroundTheory.Heights₂.Heights.ChowlaSelberg


