-- Prove2me | solution 1 for PositivityTheory.ThKW.Eta.exists_sep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T18:29:19.25832+00:00
-- url     : https://prove2.me/submissions/882c99a1-11e3-434d-8734-9cef4d39aa63

import Mathlib
import Definitions.hex_17.hex_d4.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_EtaDef
import Definitions.hex_72.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryHeckeCharacterExtendingBaseCharacte
import Definitions.hex_90.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCongruenceKernelIdeleCharacterTrivialAtInf
import Definitions.hex_f6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemTensorCongruenceOfSupportedAtInfinity
import Definitions.hex_93.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHalfAbstract
import Definitions.hex_19.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitEqNormCompletionTensorOfIsInertAt
import Definitions.hex_24.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFieldCompletionTensorOfIsInertAtStatement
import Definitions.hex_67.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceSplitOrInertStatement
import Definitions.hex_33.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemNormGroupIffEverywhereNorm
import Definitions.hex_20.hex_ad.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_MemSEOfFin
import Theorems.hex_5c.hex_72.Thm_PositivityTheory_ThKW_Eta_sing_self
import Theorems.hex_b9.hex_0f.Thm_PositivityTheory_ThKW_Eta_sing_ne
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_2d.hex_4b.Thm_GlobalTheory_AdLat_OpenLat_exists_nsmul_adele
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_b4.hex_c3.Thm_GlobalTheory_HCChar_IsCartanSub_isClosed
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_08.hex_6a.Thm_GlobalTheory_QNorm_NormOpen_continuous_eval
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Topology
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF Formalism.IndefR.LiftF
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.HeckeExtend GlobalTheory.HeckeExtend.AtInf GlobalTheory.SplitDetCharF
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.Eta
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace PositivityTheory.ThKW.Eta
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) : ∃ N : ℕ, 0 < N ∧ ∀ y : F, IsIntegral ℤ y → (∀ φ : F →+* ℂ, ‖φ y‖ ≤ 8) →
    ∀ c ∈ v.adicCompletionIntegers F, algebraMap F (Fv F v) y = N • c → y = 0 := by
  have hfin := NumberField.Embeddings.finite_of_norm_le F ℂ 8
  have hc : Continuous fun b : Af F => evalV F v b := RestrictedProduct.continuous_eval v
  let Z : Set (Fv F v) := algebraMap F (Fv F v) '' ({y : F | IsIntegral ℤ y ∧ ∀ φ : F →+* ℂ, ‖φ y‖ ≤ 8} \ {0})
  have hZ : Z.Finite := (hfin.subset Set.diff_subset).image _
  have h0 : (fun b : Af F => evalV F v b) ⁻¹' Zᶜ ∈ 𝓝 (0 : Af F) := by
    refine (hZ.isClosed.isOpen_compl.preimage hc).mem_nhds ?_
    rintro ⟨y, hy, e⟩
    have e' : algebraMap F (Fv F v) y = 0 := e.trans (map_zero (evalV F v))
    exact hy.2 ((map_eq_zero _).1 e')
  obtain ⟨N, hN, hW⟩ := GlobalTheory.AdLat.OpenLat.exists_nsmul_adele F _ h0
  refine ⟨N, hN, fun y h1 h2 c hc' e => ?_⟩
  by_contra hy
  refine hW (sing v c) (fun w => ?_) ⟨y, ⟨⟨h1, h2⟩, hy⟩, ?_⟩
  · show evalV F w (sing v c) ∈ _
    by_cases h : w = v
    · subst h; rw [sing_self]; exact hc'
    · rw [sing_ne _ h]; exact zero_mem _
  · show _ = evalV F v (N • sing v c)
    rw [map_nsmul, sing_self, e]
end PositivityTheory.ThKW.Eta
