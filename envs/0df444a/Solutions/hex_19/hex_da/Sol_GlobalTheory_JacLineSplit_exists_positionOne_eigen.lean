-- Prove2me | solution 1 for GlobalTheory.JacLineSplit.exists_positionOne_eigen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T06:55:40.772779+00:00
-- url     : https://prove2.me/submissions/8ed7c58a-25aa-4e74-bed4-60a14c6667ec

import Mathlib
import Definitions.hex_b1.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinePlace
import Definitions.hex_c3.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipAugLeJacKer
import Definitions.hex_d0.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCharacterSmoothUnitary
import Definitions.hex_46.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedLineKernelDecomposition
import Definitions.hex_59.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodPlaceInducedIntertwinerExistsStatement
import Definitions.hex_b6.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleAdaptedLocalPlaceExtensionStatement
import Definitions.hex_74.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedLocalVectorSplit
import Theorems.hex_fb.hex_37.Thm_GlobalTheory_JacLineSplit_mem_of_map_twKer
import Theorems.hex_10.hex_1c.Thm_GlobalTheory_JacLineSplit_map_sub_sub
import Theorems.hex_1f.hex_d5.Thm_GlobalTheory_JacLineSplit_map_eig
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_b6.hex_46.Thm_Formalism_FourierDecayAlt_P_LieListProducts_hsum
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_a8.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_lt
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_61.hex_01.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_lt
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_79.hex_62.Thm_Formalism_FourierDecayAlt_P_RecText_geo
import Theorems.hex_e3.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x8_key
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_59.hex_30.Thm_GlobalTheory_ChrWSmooth_continuous_chrW
import Theorems.hex_d5.hex_97.Thm_GlobalTheory_ChrWSmooth_isUnitaryChar_chrW
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_d4.hex_81.Thm_GlobalTheory_HolDS_IsHolChamber_lt
import Theorems.hex_91.hex_f7.Thm_GlobalTheory_IsotropicVectorExistence_key
import Theorems.hex_d5.hex_cc.Thm_GlobalTheory_JacquetLine_augAt_le_jacKer
import Theorems.hex_c8.hex_6a.Thm_GlobalTheory_JacquetLine_unipAug_le_jacKer
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_a6.hex_10.Thm_GlobalTheory_RootEx_UniformLattices_isOpen_ker_of_continuous
import Theorems.hex_d8.hex_5f.Thm_GlobalTheory_SplitPlace_smul_mem
import Theorems.hex_53.hex_62.Thm_GlobalTheory_T_good_place_induced_intertwiner_exists
import Theorems.hex_37.hex_35.Thm_GlobalTheory_T_induced_line_kernel_decomposition
import Theorems.hex_b9.hex_da.Thm_GlobalTheory_T_triple_adapted_local_place_extension
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent GlobalTheory.CuspBlock GlobalTheory.JacLineSplit
open GlobalTheory GlobalTheory.JacLineSplit
namespace GlobalTheory.JacLineSplit
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' → ∀ (d₁ : ℕ) (W₁ : Spc F E d₁) (H' : Plane E (a + a') d₁) (i₀ i₁ : ℕ), H'.IsAdapted σ B G.W W₁ i₀ i₁ → ∀ v, X.Good v → ∀ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 F) = v → ∀ φ ∈ SB (Fin a × Fin (a + a') → Fv F v), ∃ φa ∈ SB (Fin a × Fin (a + a') → Fv F v), ∃ φb ∈ SB (Fin a × Fin (a + a') → Fv F v), φ - φa - φb ∈ GlobalTheory.JacquetLine.jacKer om H' v ∧ (∀ (x : (w.adicCompletion E)ˣ) (m : UA σ G.W.J), IsLevi (W₁ := W₁) H' (locIdele F w x) 1 m → m ∈ UAt σ G.W (evFin F v) → ∀ φ₁ ∈ SB (Fin a × Fin (a + a') → Fv F v), Acts (evFin F v) (om (1, m)) φa φ₁ → φ₁ - ((GlobalTheory.CtTyp.twAbs X.α ((a' : ℝ) / 2) (locIdele F w x) : ℂˣ) : ℂ) • φa ∈ GlobalTheory.JacquetLine.jacKer om H' v) ∧ (∀ (x : (w.adicCompletion E)ˣ) (m : UA σ G.W.J), IsLevi (W₁ := W₁) H' (locIdele F w x) 1 m → m ∈ UAt σ G.W (evFin F v) → ∀ φ₁ ∈ SB (Fin a × Fin (a + a') → Fv F v), Acts (evFin F v) (om (1, m)) φb φ₁ → φ₁ - ((GlobalTheory.CtTyp.twAbs X.β ((a : ℝ) / 2) (locIdele F w x) : ℂˣ) : ℂ) • φb ∈ GlobalTheory.JacquetLine.jacKer om H' v) := by
  intro hKP F E _ _ _ _ _ σ B a a' G X om om' hT d₁ W₁ H' i₀ i₁ hH' v hv w hw φ hφ
  have h2 : 2 ≤ a + a' := by have := hT.geo.aBig; omega
  obtain ⟨t, c', hlift, hlev⟩ := GlobalTheory.T.triple_adapted_local_place_extension F E σ B a a' G X om om' hT h2 d₁ W₁ H' i₀ i₁ hH' v hv w hw
  obtain ⟨P, c, hsurj, hker, hex, heq⟩ := GlobalTheory.T.good_place_induced_intertwiner_exists hKP F E σ B a a' G X om om' hT v hv t
  have hconj : ∀ g : GL (Fin (a + a')) (Fv F v), c' * g * c'⁻¹ = c * ((c⁻¹ * c') * g * (c⁻¹ * c')⁻¹) * c⁻¹ := by
    intro g; group
  have key := mem_of_map_twKer (indAA (Fv F v) a a' ![chrW X.α t, chrW X.β t]) (unipRad (Fv F v) (linePlace h2)) P
    (SB (Fin a × Fin (a + a') → Fv F v)) (GlobalTheory.JacquetLine.jacKer om H' v) (augAt om v)
    (GlobalTheory.JacquetLine.augAt_le_jacKer om H' v) (c⁻¹ * c') hsurj hker (by
      intro n hn ψ hψ
      obtain ⟨u, hu, huv, hmu⟩ := hlift n hn
      obtain ⟨ψ₁, hψ₁, hact⟩ := hex u huv ψ hψ
      exact ⟨ψ₁, hψ₁, GlobalTheory.JacquetLine.unipAug_le_jacKer om H' v
        (Submodule.subset_span ⟨u, hu, huv, ψ, hψ, ψ₁, hψ₁, hact, rfl⟩),
        heq u huv _ (by rw [hmu, hconj]) ψ hψ ψ₁ hψ₁ hact⟩)
  have hsm : ∀ j, IsSmoothChar ((![chrW X.α t, chrW X.β t] : Fin 2 → (Fv F v)ˣ →* ℂˣ) j) := by
    intro j; fin_cases j
    · exact GlobalTheory.RootEx.UniformLattices.isOpen_ker_of_continuous _
        (GlobalTheory.ChrWSmooth.continuous_chrW hT.chars.heckeα.1 t)
    · exact GlobalTheory.RootEx.UniformLattices.isOpen_ker_of_continuous _
        (GlobalTheory.ChrWSmooth.continuous_chrW hT.chars.heckeβ.1 t)
  have hun : ∀ j, IsUnitaryChar ((![chrW X.α t, chrW X.β t] : Fin 2 → (Fv F v)ˣ →* ℂˣ) j) := by
    intro j; fin_cases j
    · exact GlobalTheory.ChrWSmooth.isUnitaryChar_chrW _ t
    · exact GlobalTheory.ChrWSmooth.isUnitaryChar_chrW _ t
  obtain ⟨fa, fb, hsum, hea, heb⟩ := GlobalTheory.T.induced_line_kernel_decomposition (Fv F v) hKP.geometricLemmaFiltration a a' hT.geo.lt h2
    ![chrW X.α t, chrW X.β t] hsm hun (indAA (Fv F v) a a' ![chrW X.α t, chrW X.β t] (c⁻¹ * c')⁻¹ (P φ))
  obtain ⟨φa, hφa, hPa⟩ := hsurj (indAA (Fv F v) a a' ![chrW X.α t, chrW X.β t] (c⁻¹ * c') fa)
  obtain ⟨φb, hφb, hPb⟩ := hsurj (indAA (Fv F v) a a' ![chrW X.α t, chrW X.β t] (c⁻¹ * c') fb)
  refine ⟨φa, hφa, φb, hφb, ?_, ?_, ?_⟩
  · exact key _ hsum _ (sub_mem (sub_mem hφ hφa) hφb) (map_sub_sub _ P _ hPa hPb)
  · intro x m hm hmv φ₁ hφ₁ hact
    obtain ⟨y, hya, -, hlv⟩ := hlev x
    have h1 := heq m hmv _ (by rw [hlv m hm hmv, hconj]) φa hφa φ₁ hφ₁ hact
    rw [hya]
    exact key _ (hea y) _ (sub_mem hφ₁ (Submodule.smul_mem _ _ hφa)) (map_eig _ P _ _ _ hPa h1)
  · intro x m hm hmv φ₁ hφ₁ hact
    obtain ⟨y, -, hyb, hlv⟩ := hlev x
    have h1 := heq m hmv _ (by rw [hlv m hm hmv, hconj]) φb hφb φ₁ hφ₁ hact
    rw [hyb]
    exact key _ (heb y) _ (sub_mem hφ₁ (Submodule.smul_mem _ _ hφb)) (map_eig _ P _ _ _ hPb h1)
end GlobalTheory.JacLineSplit
