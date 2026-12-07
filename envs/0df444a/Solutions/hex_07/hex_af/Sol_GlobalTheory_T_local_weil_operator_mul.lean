-- Prove2me | solution 1 for GlobalTheory.T.local_weil_operator_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:59:57.768745+00:00
-- url     : https://prove2.me/submissions/d0332c25-baf2-4213-be11-b14201a1f216

import Mathlib
import Definitions.hex_2c.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalWeilOperatorMul
import Mathlib
import Definitions.hex_92.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocOpInfMul
import Definitions.hex_51.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalWeilOperatorMulStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_ab.hex_b4.Thm_P2M_GlobalTheory_ThK_InfB_locOpInf_mul_V__8924f2d56da1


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.FunPr.Hypotheses₂ → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ)
    (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' →
    ∀ p ∈ UAt σ G.V' (evI F), ∀ g ∈ UAt σ G.V' (evI F), ∀ f : SInf F (Fin a' × Fin (a + a')),
      locOpInf (om' (p * g, 1)) f = locOpInf (om' (p, 1)) (locOpInf (om' (g, 1)) f) := by
  first | exact @GlobalTheory.ThK.InfB.locOpInf_mul_V' | exact GlobalTheory.ThK.InfB.locOpInf_mul_V' | (intros; apply GlobalTheory.ThK.InfB.locOpInf_mul_V' <;> assumption)
end _root_.GlobalTheory.T
