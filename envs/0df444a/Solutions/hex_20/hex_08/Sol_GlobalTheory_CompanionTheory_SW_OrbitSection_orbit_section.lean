-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.OrbitSection.orbit_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:51:36.740591+00:00
-- url     : https://prove2.me/submissions/3acf665f-cefa-4a92-96e2-d7d395aefe82

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_b4.hex_44.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorInvolutionAlgebraPropertiesStatement
import Definitions.hex_fe.hex_a5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_UnitsOpenEmbeddingLocalTensorStatement
import Definitions.hex_1f.hex_61.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicUnitaryGroupLocallyCompactStatement
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_db.hex_3b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_WittExtensionArtinianRingStatement
import Definitions.hex_f5.hex_61.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RankOneGramMeasurableSection
import Theorems.hex_04.hex_ed.Thm_GlobalTheory_CompanionTheory_SW_OrbitSection_exists_section
import Theorems.hex_b8.hex_94.Thm_GlobalTheory_CompanionTheory_SW_OrbitSection_hform_neg_neg
import Theorems.hex_49.hex_97.Thm_GlobalTheory_CompanionTheory_SW_OrbitSection_local_refl
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_95.hex_c2.Thm_GlobalTheory_T_adelic_unitary_group_locally_compact
import Theorems.hex_3b.hex_79.Thm_GlobalTheory_T_tensor_involution_algebra_properties
import Theorems.hex_db.hex_91.Thm_GlobalTheory_T_tensor_locally_compact_ring
import Theorems.hex_e0.hex_25.Thm_GlobalTheory_T_units_open_embedding_local_tensor
import Theorems.hex_09.hex_59.Thm_GlobalTheory_T_witt_extension_artinian_ring
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.OrbitSection
namespace GlobalTheory.CompanionTheory.SW.OrbitSection
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → ∀ (R : Type) [CommRing R] [Algebra F R] [TopologicalSpace R] [MeasurableSpace R] [BorelSpace R], IsLocR R → ∀ x : Fin 1 → Fin M → R ⊗[F] E, IsUnit (gramR R σ J x).det → ∃ s : (Fin 1 → Fin M → R ⊗[F] E) → HA R σ J, Measurable s ∧ (∀ y, gramR R σ J y = gramR R σ J x → actW R σ J (s y) x = y) ∧ ∀ C : Set (Fin 1 → Fin M → R ⊗[F] E), IsCompact C → ∃ C' : Set (HA R σ J), IsCompact C' ∧ ∀ y ∈ C, gramR R σ J y = gramR R σ J x → s y ∈ C' := by
  intro F E _ _ _ _ _ σ hCM M J hJ R _ _ _ _ _ hLoc x hx
  obtain ⟨hTR, hLC, hSC, hT2, hArt, hRed, -, -⟩ := id hLoc
  haveI := hTR; haveI := hLC; haveI := hSC; haveI := hT2; haveI := hArt; haveI := hRed
  obtain ⟨hKr, hKl, hKs, hKt, hσc, -, -, hBor, -, hgram⟩ := GlobalTheory.T.tensor_locally_compact_ring F E σ hCM R
  haveI := hKr; haveI := hKl; haveI := hKs; haveI := hKt
  obtain ⟨hHg, -, -, -, hHb, hact⟩ := GlobalTheory.T.adelic_unitary_group_locally_compact F E σ hCM M J hJ R
  haveI := hHg; haveI := hHb
  obtain ⟨-, -, h2, hinv, -, -, -⟩ := GlobalTheory.T.tensor_involution_algebra_properties F E σ hCM R
  have hUe := GlobalTheory.T.units_open_embedding_local_tensor F E σ hCM R hLoc
  haveI := hBor 1 M
  have hZ : IsClosed {y : Fin 1 → Fin M → R ⊗[F] E | gramR R σ J y = gramR R σ J x} :=
    isClosed_eq (hgram 1 M J) continuous_const
  have hJk : ∀ i j, sigR R σ (JR R J j i) = JR R J i j := by
    intro i j
    simp [sigR, inclR, JR, Matrix.map_apply, hJ.1 i j]
  have hdet : IsUnit (hform (sigR R σ) (JR R J) (x 0) (x 0)) := by
    have := hx
    rw [Matrix.det_fin_one] at this
    exact this
  obtain ⟨s, hs, hsP, hsC⟩ := exists_section (1 : HA R σ J)
    {y : Fin 1 → Fin M → R ⊗[F] E | gramR R σ J y = gramR R σ J x} hZ
    (fun g y => actW R σ J g x = y) (by
      intro y₀ hy₀
      have hZ0 : ∀ y : Fin 1 → Fin M → R ⊗[F] E, gramR R σ J y = gramR R σ J x →
          hform (sigR R σ) (JR R J) (y 0) (y 0) = hform (sigR R σ) (JR R J) (x 0) (x 0) :=
        fun y hy => congrFun (congrFun hy 0) 0
      have hβ := hZ0 y₀ hy₀
      obtain ⟨U, hUo, huU, t, ht, htv⟩ := local_refl (sigR R σ) hσc hinv (JR R J) hJk hUe h2 (y₀ 0)
        (hβ ▸ hdet)
      have hgp : gramR R σ J x = gramR R σ J (fun a => - y₀ a) := by
        ext a b
        rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]
        show hform (sigR R σ) (JR R J) (x 0) (x 0) = hform (sigR R σ) (JR R J) (- y₀ 0) (- y₀ 0)
        rw [hform_neg_neg, hβ]
      obtain ⟨h₀, hh₀⟩ := GlobalTheory.T.witt_extension_artinian_ring F E σ hCM M J hJ R 1 x _ hgp hx
      have hmem : ∀ y ∈ (fun y : Fin 1 → Fin M → R ⊗[F] E => y 0) ⁻¹' U ∩
          {y : Fin 1 → Fin M → R ⊗[F] E | gramR R σ J y = gramR R σ J x},
          y 0 ∈ U ∧ hform (sigR R σ) (JR R J) (y 0) (y 0) = hform (sigR R σ) (JR R J) (y₀ 0) (y₀ 0) :=
        fun y hy => ⟨hy.1, (hZ0 y hy.2).trans hβ.symm⟩
      classical
      let g : ((fun y : Fin 1 → Fin M → R ⊗[F] E => y 0) ⁻¹' U ∩
          {y : Fin 1 → Fin M → R ⊗[F] E | gramR R σ J y = gramR R σ J x} : Set _) → HA R σ J :=
        fun y => t ⟨y.1 0, hmem y.1 y.2⟩
      have hg : Continuous g := ht.comp (Continuous.subtype_mk
        ((continuous_apply 0).comp continuous_subtype_val) _)
      refine ⟨_, hUo.preimage (continuous_apply 0), huU,
        fun y => if hy : y ∈ (fun y : Fin 1 → Fin M → R ⊗[F] E => y 0) ⁻¹' U ∩
          {y : Fin 1 → Fin M → R ⊗[F] E | gramR R σ J y = gramR R σ J x} then g ⟨y, hy⟩ * h₀ else 1,
        ?_, ?_⟩
      · rw [continuousOn_iff_continuous_restrict]
        refine (hg.mul (continuous_const (y := h₀))).congr fun y => ?_
        show g y * h₀ = (if hy : y.1 ∈ (fun y : Fin 1 → Fin M → R ⊗[F] E => y 0) ⁻¹' U ∩
          {y : Fin 1 → Fin M → R ⊗[F] E | gramR R σ J y = gramR R σ J x} then g ⟨y.1, hy⟩ * h₀ else 1)
        rw [dif_pos y.2]
      · intro y hy
        simp only [dif_pos hy]
        rw [(hact 1).2.2.1, hh₀]
        funext a
        rw [Fin.fin_one_eq_zero a]
        exact htv ⟨y 0, hmem y hy⟩)
  exact ⟨s, hs, fun y hy => hsP y hy, fun C hC => hsC C hC⟩
end GlobalTheory.CompanionTheory.SW.OrbitSection
