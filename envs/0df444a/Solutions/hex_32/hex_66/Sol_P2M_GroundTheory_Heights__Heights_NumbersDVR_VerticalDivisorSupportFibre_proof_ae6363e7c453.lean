-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_VerticalDivisorSupportFibre_proof_ae6363e7c453
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:56:59.061867+00:00
-- url     : https://prove2.me/submissions/9d88dac8-d1b3-4ba8-bfef-2e187c7b830d

import Mathlib
import Definitions.hex_37.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsMoreExtra
import Definitions.hex_0c.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ClassListMapDomainPerm
import Definitions.hex_2c.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinVertDivIff
import Definitions.hex_19.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PVerticalComponentFibre
import Definitions.hex_d5.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PFibreVarieties
import Definitions.hex_08.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericFibProps
import Definitions.hex_99.hex_18.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericDimBound
import Definitions.hex_be.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PMaximalIdealHeightFG
import Definitions.hex_5a.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericDimGe
import Definitions.hex_c3.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSpecialIdealCorresp
import Definitions.hex_3e.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSpecialIdealMultiHomog
import Definitions.hex_96.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSupSpanMultiHomog
import Definitions.hex_f2.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PMinimalPrimeMultiHomog
import Definitions.hex_fa.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSpecialQuotDim
import Definitions.hex_3d.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PComponentDim
import Definitions.hex_61.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PVocabMultiHomogIdeal
import Definitions.hex_54.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PVocabMultiHomog
import Definitions.hex_b0.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinVertDivSupportFibre
import Theorems.hex_27.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_VerticalDivisorSupportFibre_fibreVarieties_30106ced6961
import Theorems.hex_30.hex_25.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BundleExamples_isModelOver_iff_72f2abf14dfc
import Theorems.hex_06.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BundleExamples_ratCyc_eq_f84cd3040ff4
import Theorems.hex_bb.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BundleExamples_redIdeal_eq_c2f4dec74c00
import Theorems.hex_28.hex_22.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ComponentDim_proof_689d3a72ffec
import Theorems.hex_79.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_CutByForm_proof_b44260dcf444
import Theorems.hex_fb.hex_16.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FibreVarieties_proof_00e529182eaf
import Theorems.hex_5e.hex_24.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericDimBound_proof_f8c74c67c7b2
import Theorems.hex_da.hex_35.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericDimGe_proof_0b250c56ce6b
import Theorems.hex_1e.hex_35.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericFibProps_proof_2daf7a7447fa
import Theorems.hex_0d.hex_68.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MaximalIdealHeightFG_proof_60a444887d99
import Theorems.hex_06.hex_57.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MinimalPrimeMultiHomog_proof_00f169244e2b
import Theorems.hex_31.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_Representative_proof_61b56da860aa
import Theorems.hex_27.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialIdealCorresp_proof_bd738eb41ba7
import Theorems.hex_77.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialIdealMultiHomog_proof_41306882bd1b
import Theorems.hex_1c.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialQuotDim_proof_5536281ab8d6
import Theorems.hex_0c.hex_05.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SupSpanMultiHomog_proof_861d53cbe2c3
import Theorems.hex_fc.hex_d1.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_UniformiserCase_proof_3d83087b97ab
import Theorems.hex_85.hex_f3.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_VerticalComponentFibre_proof_ae59023475ac
import Theorems.hex_49.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_VerticalDivisorCharacterisation_proof_037b62304aa2
import Theorems.hex_89.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_VocabMultiHomogIdeal_proof_6afd59a7e16a
import Theorems.hex_4f.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_VocabMultiHomog_proof_8751c6dffe37


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
namespace GroundTheory.Heights₂.Heights.NumbersDVR
namespace VerticalDivisorSupportFibre
theorem _root_.solution : VerticalDivisorSupportFibre.Statement := by
  classical
  intro O _ _ _ K _ ι _ P d hP b f g hV W hW
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨-, hP1⟩ := (BundleExamples.isModelOver_iff O P d).mp hP
  have hV1 := (VerticalDivisorCharacterisation.proof O K ι P ϖ b f g hϖ hP1.multiProj).mp hV
  rw [BundleExamples.ratCyc_eq] at hW
  have hϖW := hV1.vertical W hW
  rw [BundleExamples.redIdeal_eq]

  have key : ∀ (h : MRing ι O) (bh : K → ℕ), IsMultiHomog h bh → h ∉ P → divCycle P h W ≠ 0 →
      ReciprocityTheory.ChartRestriction.G.AI.I1.IsProjVarF (specialIdeal W) d := by
    intro h bh hh hhP hne
    unfold divCycle at hne
    split_ifs at hne with hc
    · obtain ⟨hmp, hdim⟩ := VerticalComponentFibre.proof VerticalDivisorSupportFibre.fibreVarieties O ϖ hϖ
        K ι P d hP1 h bh hh hhP W hc.1 hc.2 hϖW
      obtain ⟨hpr, hho, hre⟩ := hmp
      exact ⟨⟨hpr, (VocabMultiHomogIdeal.proof VocabMultiHomog.proof _ K ι _).2 hho, hre⟩, hdim⟩
    · exact absurd rfl hne
  obtain ⟨bf, bg, hf, hg, -⟩ := hV1.degrees
  by_cases hfW : divCycle P f W = 0
  · refine key g bg hg hV1.den_not_mem fun hgW => hW ?_
    simp [ratDiv, hfW, hgW]
  · exact key f bf hf hV1.num_not_mem hfW
end VerticalDivisorSupportFibre
end GroundTheory.Heights₂.Heights.NumbersDVR
