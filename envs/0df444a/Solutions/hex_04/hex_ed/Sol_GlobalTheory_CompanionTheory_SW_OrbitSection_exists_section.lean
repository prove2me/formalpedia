-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.OrbitSection.exists_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:29:38.40122+00:00
-- url     : https://prove2.me/submissions/d4173105-1e9e-4328-b050-7c124b64af36

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_b4.hex_44.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorInvolutionAlgebraPropertiesStatement
import Definitions.hex_fe.hex_a5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_UnitsOpenEmbeddingLocalTensorStatement
import Definitions.hex_1f.hex_61.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicUnitaryGroupLocallyCompactStatement
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_db.hex_3b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_WittExtensionArtinianRingStatement
import Definitions.hex_f5.hex_61.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RankOneGramMeasurableSection
import Theorems.hex_c4.hex_81.Thm_GlobalTheory_CompanionTheory_SW_OrbitSection_selT_of_mem
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
theorem _root_.solution {W G : Type*} [TopologicalSpace W] [LocallyCompactSpace W]
    [SecondCountableTopology W] [T2Space W] [MeasurableSpace W] [BorelSpace W]
    [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] (g₁ : G) (Z : Set W) (hZ : IsClosed Z)
    (P : G → W → Prop)
    (loc : ∀ y₀ ∈ Z, ∃ U : Set W, IsOpen U ∧ y₀ ∈ U ∧ ∃ f : W → G,
      ContinuousOn f (U ∩ Z) ∧ ∀ y ∈ U ∩ Z, P (f y) y) :
    ∃ s : W → G, Measurable s ∧ (∀ y ∈ Z, P (s y) y) ∧
      ∀ C : Set W, IsCompact C → ∃ C' : Set G, IsCompact C' ∧ ∀ y ∈ C, y ∈ Z → s y ∈ C' := by
  classical
  rcases Z.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => g₁, measurable_const, by simp, fun C _ => ⟨∅, isCompact_empty, by simp⟩⟩
  have loc' : ∀ y₀ : Z, ∃ L : Set W, IsCompact L ∧ y₀.1 ∈ interior L ∧ ∃ f : W → G,
      ContinuousOn f (L ∩ Z) ∧ ∀ y ∈ L ∩ Z, P (f y) y := by
    rintro ⟨y₀, hy₀⟩
    obtain ⟨U, hU, hyU, f, hf, hP⟩ := loc y₀ hy₀
    obtain ⟨L, hL, hyL, hLU⟩ := exists_compact_between (isCompact_singleton (x := y₀)) hU
      (Set.singleton_subset_iff.2 hyU)
    have hsub : L ∩ Z ⊆ U ∩ Z := Set.inter_subset_inter_left _ hLU
    exact ⟨L, hL, hyL (Set.mem_singleton _), f, hf.mono hsub, fun y hy => hP y (hsub hy)⟩
  choose L hLc hLi f hfc hfP using loc'
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable (fun y₀ : Z => interior (L y₀))
    (fun _ => isOpen_interior)
  have hcov : ∀ y ∈ Z, ∃ i ∈ T, y ∈ interior (L i) := by
    intro y hy
    have : y ∈ ⋃ i ∈ T, interior (L i) := by
      rw [hTU]; exact Set.mem_iUnion.2 ⟨⟨y, hy⟩, hLi _⟩
    simpa using this
  have hTne : T.Nonempty := by
    obtain ⟨y, hy⟩ := hne
    obtain ⟨i, hi, -⟩ := hcov y hy
    exact ⟨i, hi⟩
  obtain ⟨e, he⟩ := hTc.exists_eq_range hTne
  set V : ℕ → Set W := fun k => interior (L (e k)) with hV
  have hVo : ∀ k, IsOpen (V k) := fun k => isOpen_interior
  have hcov' : ∀ y ∈ Z, ∃ k, y ∈ V k := by
    intro y hy
    obtain ⟨i, hi, hyi⟩ := hcov y hy
    rw [he] at hi
    obtain ⟨k, rfl⟩ := hi
    exact ⟨k, hyi⟩
  have hVL : ∀ k, V k ∩ Z ⊆ L (e k) ∩ Z := fun k =>
    Set.inter_subset_inter_left _ interior_subset
  set p := selP Z V with hpdef
  set t := selT g₁ Z V (fun k => f (e k)) with htdef
  have ht : ∀ n, Measurable (t n) := by
    rintro (_ | k)
    · exact measurable_const
    · exact (ContinuousOn.measurable_piecewise ((hfc _).mono (hVL k)) continuousOn_const
        ((hVo k).measurableSet.inter hZ.measurableSet) :)
  have hp : ∀ n, MeasurableSet {y | p n y} := by
    rintro (_ | k)
    · exact hZ.measurableSet.compl
    · exact (hVo k).measurableSet
  have hex : ∀ y, ∃ n, p n y := by
    intro y
    by_cases hy : y ∈ Z
    · obtain ⟨k, hk⟩ := hcov' y hy
      exact ⟨k + 1, hk⟩
    · exact ⟨0, hy⟩
  have hfind : ∀ y : W, y ∈ Z → ∃ k : ℕ, Nat.find (hex y) = k + 1 ∧ y ∈ V k := by
    intro y hy
    have hs := Nat.find_spec (hex y)
    rcases hn : Nat.find (hex y) with _ | k
    · rw [hn] at hs; exact absurd hy hs
    · rw [hn] at hs; exact ⟨k, rfl, hs⟩
  have hval : ∀ y : W, y ∈ Z → ∃ k : ℕ, Nat.find (hex y) = k + 1 ∧ y ∈ V k ∧
      t (Nat.find (hex y)) y = f (e k) y := by
    intro y hy
    obtain ⟨k, hk, hyk⟩ := hfind y hy
    refine ⟨k, hk, hyk, ?_⟩
    rw [hk]
    exact selT_of_mem g₁ Z V _ k ⟨hyk, hy⟩
  refine ⟨fun y => t (Nat.find (hex y)) y, Measurable.find ht hp hex, ?_, ?_⟩
  · intro y hy
    obtain ⟨k, -, hyk, h⟩ := hval y hy
    simp only [h]
    exact hfP _ y (hVL k ⟨hyk, hy⟩)
  · intro C hC
    have hCZ : IsCompact (C ∩ Z) := hC.inter_right hZ
    obtain ⟨S, hS⟩ := hCZ.elim_finite_subcover V hVo (fun y hy => by
      obtain ⟨k, hk⟩ := hcov' y hy.2
      exact Set.mem_iUnion.2 ⟨k, hk⟩)
    refine ⟨⋃ k ∈ Finset.range (S.sup id + 1), f (e k) '' (L (e k) ∩ Z),
      (Finset.range _).isCompact_biUnion fun k _ =>
        ((hLc _).inter_right hZ).image_of_continuousOn (hfc _), ?_⟩
    intro y hyC hyZ
    obtain ⟨k, hk, hyk, h⟩ := hval y hyZ
    have hmem := hS ⟨hyC, hyZ⟩
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨j, hj, hyj⟩ := hmem
    have hle : Nat.find (hex y) ≤ j + 1 := Nat.find_min' (hex y) hyj
    have hkj : k ≤ S.sup id := by
      have : j ≤ S.sup id := Finset.le_sup (f := id) hj
      omega
    simp only [h]
    exact Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 (by omega)))
      ⟨y, hVL k ⟨hyk, hyZ⟩, rfl⟩
end GlobalTheory.CompanionTheory.SW.OrbitSection
