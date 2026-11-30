-- Prove2me | Definitions.hex_a9.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEmbeddingPieces
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEmbeddingPieces
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T08:31:02.364548+00:00
-- url     : https://prove2.me/theorems/a98314f7-dfc8-5d15-9dce-e2f9a11d17d2
-- title:
--   Statements Embedding Pieces
-- statement:
--   Definitions and structural lemmas for Statements Embedding Pieces, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsEmbeddingPieces.lean

import Mathlib
import Definitions.hex_c2.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEmbeddingWeight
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Topology
noncomputable section
def EmbeddingPieces.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω]
    (F : Type) [Field F] [NumberField F] [Algebra F Ω]
    (y : (Σ k, ι k) → Ω) (D : ℕ) (L : Fin D → HermLine ι) (c : (F →+* ℂ) → ℝ)
    (w : ((Σ k, ι k) → ℂ) → ℝ),
    IsArithVar (mCoordIdeal y) (D + 1) → Birational y → (∀ j, IsSmoothHerm (L j)) →
    (∀ z ∈ mcPts (mCoordIdeal y), ∃! sg : F →+* ℂ, LiesOver y sg z) →
    (∀ z ∈ mcPts (mCoordIdeal y), ∀ sg : F →+* ℂ, LiesOver y sg z → w =ᶠ[𝓝 z] fun _ => c sg) →
    ptsIntegral (mCoordIdeal y) (pot L) w =
      (∑ sg, c sg) / Fintype.card (F →+* ℂ) * ptsIntegral (mCoordIdeal y) (pot L) (fun _ => 1)
section Inhabitants
open ProjLine
end Inhabitants
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


