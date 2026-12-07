-- Prove2me | solution 1 for GlobalTheory.T.local_stabilizer_haar_right_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T03:03:48.163537+00:00
-- url     : https://prove2.me/submissions/117f33d7-3347-4026-a1cd-19e5ff301186

import Mathlib
import Definitions.hex_c7.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalStabilizerHaarRightInvariant
import Mathlib
import Definitions.hex_c7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeEvFun
import Definitions.hex_17.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsPowApply
import Definitions.hex_bb.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalStabilizerHaarRightInvariantStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_f1.hex_01.Thm_GlobalTheory_ThK_LemF_QuotInv_QUnimod_stabAt_isMulRightInvariant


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
open GlobalTheory.ThK.LemF.QuotInv
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (b a' : ℕ)
    (G : Geo σ (b + 2) a') (G₁ : Geo σ b a') (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' →
    ∀ X om om' om₁ om₁', IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' → ∀ (v : Pl F),
    ∀ μ : Measure (stabAt σ G.V (evFin F v) H.x), μ.IsHaarMeasure → μ.IsMulRightInvariant := by
  first | exact @GlobalTheory.ThK.LemF.QuotInv.QUnimod.stabAt_isMulRightInvariant | exact GlobalTheory.ThK.LemF.QuotInv.QUnimod.stabAt_isMulRightInvariant | (intros; apply GlobalTheory.ThK.LemF.QuotInv.QUnimod.stabAt_isMulRightInvariant <;> assumption)
end _root_.GlobalTheory.T
