-- Prove2me | solution 1 for GlobalTheory.T.hermitian_square_norm_gram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:23:57.606383+00:00
-- url     : https://prove2.me/submissions/d2c68dc1-b5a6-48c7-97bd-7b679f754c21

import Mathlib
import Definitions.hex_d1.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HermitianSquareNormGram
import Definitions.hex_1b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ToXQFst
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_1e.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HermitianSquareNormGramStatement
import Theorems.hex_2d.hex_25.Thm_GlobalTheory_CompanionTheory_Ar_TorusUnif_sqAt_sum_eq_gram
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.TorusUnif
open scoped CategoryTheory.Obj
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (L : Type) [Field L] [NumberField L] (B : GroundTheory.Heights₂.Heights.HermitianBundle.{0} L) (σ : L →+* ℂ) (n : ℕ)
    (ε : Fin n → B.carrier) (Γ : Matrix (Fin n) (Fin n) ℂ),
    (∀ a b, Γ a b = (B.metric.form σ).inner ((1 : GroundTheory.Heights₂.Heights.ComplexAt σ) ⊗ₜ[𝓞 L] ε a)
      ((1 : GroundTheory.Heights₂.Heights.ComplexAt σ) ⊗ₜ[𝓞 L] ε b)) → ∀ w : Fin n → ℂ,
    sqAt B σ (∑ a, GroundTheory.Heights₂.Heights.ComplexAt.ofComplex σ (w a) ⊗ₜ[𝓞 L] ε a) = (star w ⬝ᵥ (Γ *ᵥ w)).re := by
  first | exact @GlobalTheory.CompanionTheory.Ar.TorusUnif.sqAt_sum_eq_gram | exact GlobalTheory.CompanionTheory.Ar.TorusUnif.sqAt_sum_eq_gram | (intros; apply GlobalTheory.CompanionTheory.Ar.TorusUnif.sqAt_sum_eq_gram <;> assumption)
end _root_.GlobalTheory.T
