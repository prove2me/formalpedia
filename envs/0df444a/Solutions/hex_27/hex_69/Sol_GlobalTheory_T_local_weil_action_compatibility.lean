-- Prove2me | solution 1 for GlobalTheory.T.local_weil_action_compatibility
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:52:50.115899+00:00
-- url     : https://prove2.me/submissions/6f84b847-4361-4a6d-bd3c-5a7193649615

import Mathlib
import Definitions.hex_2c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalWeilActionCompatibility
import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_c5.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalWeilActionCompatibilityStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_28.hex_ba.Thm_GlobalTheory_ThK_LemF_locOp_weil_rho
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.FunPr.Hypotheses₂ → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n d : ℕ)
    (X : Spc F E n) (W : Spc F E d) (M : Model σ X W) (χX χW : Chr F E) (om : Rep σ X W) (r s r' s' : ℕ),
    IsPair B M χX χW om r s r' s' → ∀ (v : Pl F) (g : UA σ X.J) (h : UA σ W.J), g ∈ UAt σ X (evFin F v) →
    h ∈ UAt σ W (evFin F v) → ∀ (w : Matrix (Fin n) (Fin d) (AE F E)), ∀ φ ∈ SB (Fin n × Fin d → Fv F v),
      locOp v (om (g, h)) (locOp v (M.co.rho B.ψ (partFin v w)) φ) =
        locOp v (M.co.rho B.ψ (partFin v (mat g * w * (mat h)ᵀ))) (locOp v (om (g, h)) φ) := by
  first | exact @GlobalTheory.ThK.LemF.locOp_weil_rho | exact GlobalTheory.ThK.LemF.locOp_weil_rho | (intros; apply GlobalTheory.ThK.LemF.locOp_weil_rho <;> assumption)
end _root_.GlobalTheory.T
