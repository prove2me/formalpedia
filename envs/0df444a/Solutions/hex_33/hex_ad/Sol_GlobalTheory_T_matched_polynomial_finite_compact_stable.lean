-- Prove2me | solution 1 for GlobalTheory.T.matched_polynomial_finite_compact_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T06:07:55.626483+00:00
-- url     : https://prove2.me/submissions/57c88448-cd9b-461e-93b7-a53a0b258710

import Mathlib
import Definitions.hex_20.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPolynomialFiniteCompactStable
import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_12.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPolynomialFiniteCompactStableStatement
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_ThK_DescB_FinKMatch_translate_matched


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ)
    (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (R : RealMaps F a a') (Rf : FinMaps F a a'),
    GlobalTheory.ThK.KP → IsMatched B G X om om' R Rf → ∀ Φ, ∀ Φ' ∈ G.M'.So B.ψ B.τ₁, PolMatch B G X R Rf Φ Φ' → ∀ k ∈ finK σ G.W B.emb,
      om' (1, k) Φ' ∈ G.M'.So B.ψ B.τ₁ ∧ PolMatch B G X R Rf (om (1, k) Φ) (om' (1, k) Φ') := by
  first | exact @GlobalTheory.ThK.DescB.FinKMatch.translate_matched | exact GlobalTheory.ThK.DescB.FinKMatch.translate_matched | (intros; apply GlobalTheory.ThK.DescB.FinKMatch.translate_matched <;> assumption)
end _root_.GlobalTheory.T
