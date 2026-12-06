-- Prove2me | Definitions.hex_96.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsLeSup
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsLeSup
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T22:36:20.89504+00:00
-- url     : https://prove2.me/theorems/96a8e797-bf4c-57f3-9fc7-9e42b842b1d5
-- title:
--   Diffs Le Sup
-- statement:
--   Definitions and structural lemmas for Diffs Le Sup, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiffsLeSup.lean

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThK.DescB
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {a a' : ℕ}
def thetaSpanV (B : Base F E) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (R : RealMaps F a a')
    (Rf : FinMaps F a a') : Submodule ℂ (UA σ G.W.J → ℂ) :=
  Submodule.span ℂ {f | ∃ Φ, ∃ Φ' ∈ G.M'.So B.ψ B.τ₁, PolMatch B G X R Rf Φ Φ' ∧ f = G.M.I om Φ}
def thetaSpanV' (B : Base F E) (G : Geo σ a a') (X : Chars F E) (om' : Rep σ G.V' G.W) (R : RealMaps F a a')
    (Rf : FinMaps F a a') : Submodule ℂ (UA σ G.W.J → ℂ) :=
  Submodule.span ℂ {f | ∃ Φ, ∃ Φ' ∈ G.M'.So B.ψ B.τ₁, PolMatch B G X R Rf Φ Φ' ∧ f = G.M'.I om' Φ'}
end GlobalTheory.ThK.DescB
end


