-- Prove2me | solution 1 for GlobalTheory.T.weil_action_preserves_lintegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:56:00.290283+00:00
-- url     : https://prove2.me/submissions/0f5fb737-cefc-4e43-9a82-595d94c188d8

import Mathlib
import Definitions.hex_10.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilActionPreservesLintegral
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_42.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilActionPreservesLintegralStatement
import Theorems.hex_88.hex_6f.Thm_GlobalTheory_ArchimedeanActsL2_acts_lintegral_eq
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n d : ℕ) (X : Spc F E n)
    (W : Spc F E d) (M : Model σ X W) (ψ : AddChar (AF F) ℂ) (χX χW : Chr F E) (om : Rep σ X W), M.IsWeil ψ χX χW om →
    ∀ (x : UA σ X.J × UA σ W.J) (f f₁ : SInf F (Fin n × Fin d)), Acts (evI F) (om x) (⇑f) (⇑f₁) →
      ∀ μ : Measure (Fin n × Fin d → mixedEmbedding.mixedSpace F), μ.IsAddHaarMeasure →
        ∫⁻ y, ‖f₁ y‖ₑ ^ 2 ∂μ = ∫⁻ y, ‖f y‖ₑ ^ 2 ∂μ := by
  first | exact @GlobalTheory.ArchimedeanActsL2.acts_lintegral_eq | exact GlobalTheory.ArchimedeanActsL2.acts_lintegral_eq | (intros; apply GlobalTheory.ArchimedeanActsL2.acts_lintegral_eq <;> assumption)
end _root_.GlobalTheory.T
