-- Prove2me | Definitions.hex_4a.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_SuperlatticeRatio
-- name    : GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_SuperlatticeRatio
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:03:21.315681+00:00
-- url     : https://prove2.me/theorems/4ac746d3-8348-5b7e-8b15-3b617f0149a2
-- title:
--   Superlattice Ratio
-- statement:
--   Definitions and structural lemmas for Superlattice Ratio, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/SuperlatticeRatio.lean

import Mathlib
import Definitions.hex_ed.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_HeckeRatios
import Definitions.hex_76.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_StatementsWitness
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
def SuperlatticeRatio.Statement : Prop :=
  ∀ (L L' : PeriodPair) (p : ℕ) (hp : p.Prime), L.lattice ≤ L'.lattice →
    L.lattice.toAddSubgroup.relIndex L'.lattice.toAddSubgroup = p →
      ∃ τ : ℍ, (weierstrassCurve L).j = modularJ τ ∧
        latticeDiscr L'.lattice / latticeDiscr L.lattice ∈ heckeRatios ⟨p, hp.pos⟩ τ
end
end GroundTheory.Heights₂.Heights.ChowlaSelberg


