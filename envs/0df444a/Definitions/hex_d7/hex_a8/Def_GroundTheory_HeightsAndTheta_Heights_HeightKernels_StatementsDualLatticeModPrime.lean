-- Prove2me | Definitions.hex_d7.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualLatticeModPrime
-- name    : GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualLatticeModPrime
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T09:03:18.301934+00:00
-- url     : https://prove2.me/theorems/d7a8a67d-2b75-5d88-8bf5-89d1a47c063b
-- title:
--   Statements Dual Lattice Mod Prime
-- statement:
--   Definitions and structural lemmas for Statements Dual Lattice Mod Prime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/StatementsDualLatticeModPrime.lean

import Mathlib
import Definitions.hex_e0.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcResidue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
open NumberField
noncomputable section
def DualLatticeModPrime.Statement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (i : ℕ) (F : HermLattice K i) (𝔭 : Ideal (𝓞 K)), 𝔭.IsMaximal →
    ∃ σ : dualLattice F →+ (Fin i → 𝓞 K ⧸ 𝔭), Function.Surjective σ ∧
      ∀ (μ : 𝓞 K) (φ ψ : dualLattice F), (ψ : Fin i → K) = algebraMap (𝓞 K) K μ • (φ : Fin i → K) →
        σ ψ = Ideal.Quotient.mk 𝔭 μ • σ φ
end
end GroundTheory.Heights₂.Heights


