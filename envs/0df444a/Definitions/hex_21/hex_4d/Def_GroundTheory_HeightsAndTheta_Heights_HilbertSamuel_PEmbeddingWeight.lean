-- Prove2me | Definitions.hex_21.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PEmbeddingWeight
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PEmbeddingWeight
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T13:08:14.025208+00:00
-- url     : https://prove2.me/theorems/214d5b29-59b3-52c1-ab42-8f67f925e65e
-- title:
--   PEmbedding Weight
-- statement:
--   Definitions and structural lemmas for PEmbedding Weight, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PEmbeddingWeight.lean

import Mathlib
import Definitions.hex_c2.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEmbeddingWeight
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology Set ComplexConjugate Manifold
noncomputable section
namespace EmbeddingWeight
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
def blockNormSq (z : (Σ k, ι k) → ℂ) (k : K) : ℝ := ∑ i, ‖z ⟨k, i⟩‖ ^ 2
def projPt (z : (Σ k, ι k) → ℂ) : (Σ k, ι k × ι k) → ℂ :=
  fun q => z ⟨q.1, q.2.1⟩ * conj (z ⟨q.1, q.2.2⟩) / (blockNormSq z q.1 : ℂ)
def conjVec (z : (Σ k, ι k) → ℂ) : (Σ k, ι k) → ℂ := fun p => conj (z p)
end EmbeddingWeight
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


