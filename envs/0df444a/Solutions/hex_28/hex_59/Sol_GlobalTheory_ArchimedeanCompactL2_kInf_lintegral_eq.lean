-- Prove2me | solution 1 for GlobalTheory.ArchimedeanCompactL2.kInf_lintegral_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:56:00.866199+00:00
-- url     : https://prove2.me/submissions/ec6b1a86-5da1-4965-82ff-14c5ea6760c8

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ef.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarAdelicVectorsBoundsPureTensorsSlices
import Definitions.hex_e5.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchOperatorCompactUnitaryW
import Definitions.hex_86.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationL2Isometry
import Definitions.hex_10.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilActionPreservesLintegral
import Definitions.hex_95.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactWeilL2Invariant
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_88.hex_6f.Thm_GlobalTheory_ArchimedeanActsL2_acts_lintegral_eq
import Theorems.hex_29.hex_7d.Thm_GlobalTheory_WeilAdm_HaarSplit_volume_isAddHaar
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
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
open scoped Classical
open GlobalTheory GlobalTheory.ArchimedeanCompactL2
namespace GlobalTheory.ArchimedeanCompactL2
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (n d : ℕ) (X : Spc F E n) (W : Spc F E d) (M : Model σ X W) (om : Rep σ X W) (χ₁ χ₂ : Chr F E),
    B.IsGood σ → M.IsGood B.ψ → M.IsWeil B.ψ χ₁ χ₂ om → ∀ k ∈ KInf σ W B.emb, ∀ f f₁ : SInf F (Fin n × Fin d),
      Acts (evI F) (om (1, k)) (⇑f) (⇑f₁) → ∫⁻ x, ‖f₁ x‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  intro F E _ _ _ _ _ σ B n d X W M om χ₁ χ₂ _ _ hW k _ f f₁ hA
  exact GlobalTheory.ArchimedeanActsL2.acts_lintegral_eq F E σ n d X W M B.ψ χ₁ χ₂ om hW (1, k) f f₁ hA volume
    (GlobalTheory.WeilAdm.HaarSplit.volume_isAddHaar F (Fin n × Fin d))
end GlobalTheory.ArchimedeanCompactL2
