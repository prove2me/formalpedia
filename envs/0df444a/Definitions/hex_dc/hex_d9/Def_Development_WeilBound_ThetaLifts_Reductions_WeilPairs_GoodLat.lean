-- Prove2me | Definitions.hex_dc.hex_d9.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_GoodLat
-- name    : Development_WeilBound_ThetaLifts_Reductions_WeilPairs_GoodLat
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T00:34:35.893847+00:00
-- url     : https://prove2.me/theorems/dcd9876b-b26b-5728-b563-018ae4a8827c
-- title:
--   Good Lat
-- statement:
--   Definitions and structural lemmas for Good Lat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/GoodLat.lean

import Mathlib
import Definitions.hex_20.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntAFSmulMemLatOF
import Definitions.hex_45.hex_24.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_LatD
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Topology
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF MeasureTheory GlobalTheory.FinWeil GlobalTheory.FinLatF
namespace PositivityTheory.ThKW
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def hRatF (σ : E →ₐ[F] E) {nS nT : ℕ} (JS : Matrix (Fin nS) (Fin nS) E) (JT : Matrix (Fin nT) (Fin nT) E)
    (x y : Matrix (Fin nT) (Fin nS) E) : E :=
  ∑ a, ∑ b, ∑ c, ∑ d, JS⁻¹ a b * σ (y c b) * JT c d * x d a
structure GoodLat {nS nT : ℕ} (Λ : Submodule (𝓞 E) (Matrix (Fin nT) (Fin nS) E)) : Prop where
  fg : Λ.FG
  den : ∀ M : Matrix (Fin nT) (Fin nS) E, ∃ N : ℕ, 0 < N ∧ N • M ∈ Λ
def RatSD (σ : E →ₐ[F] E) {nS nT : ℕ} (JS : Matrix (Fin nS) (Fin nS) E) (JT : Matrix (Fin nT) (Fin nT) E) (ξ₀ : E)
    (Λ : Submodule (𝓞 E) (Matrix (Fin nT) (Fin nS) E)) : Prop :=
  ∀ M, M ∈ Λ ↔ ∀ M' ∈ Λ, ∃ n : ℤ, Algebra.trace ℚ E (ξ₀ * hRatF σ JS JT M M') = n
end PositivityTheory.ThKW
end


