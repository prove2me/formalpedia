-- Prove2me | Definitions.hex_ab.hex_61.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PlacePermOperatorBicommutantSpan
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PlacePermOperatorBicommutantSpan
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T15:48:28.488234+00:00
-- url     : https://prove2.me/theorems/ab61b4c4-ef76-5531-ba26-38f84a9fe022
-- title:
--   Place Perm Operator Bicommutant Span
-- statement:
--   Definitions and structural lemmas for Place Perm Operator Bicommutant Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/PlacePermOperatorBicommutantSpan.lean

import Definitions.hex_f7.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_MatDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
namespace PositivityTheory.KB.BlockInvariants
namespace WeightOneEmbedding
variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]
def embE : Matrix Ω Ω ℂ ≃ₗ[ℂ] EuclideanSpace ℂ (Ω × Ω) :=
  (Matrix.ofLinearEquiv ℂ).symm ≪≫ₗ (LinearEquiv.curry ℂ ℂ Ω Ω).symm ≪≫ₗ
    (WithLp.linearEquiv 2 ℂ (Ω × Ω → ℂ)).symm
end WeightOneEmbedding
open WeightOneEmbedding
variable {W : Type} [Fintype W] [DecidableEq W] {m q : ℕ}
end PositivityTheory.KB.BlockInvariants
end


