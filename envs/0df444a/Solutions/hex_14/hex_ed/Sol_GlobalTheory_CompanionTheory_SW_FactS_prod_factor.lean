-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.FactS.prod_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:45:35.317824+00:00
-- url     : https://prove2.me/submissions/4493c203-f6e3-490a-98bc-d096ddd387ef

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_cb.hex_bd.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ProperActionOrbitMeasureStatement
import Definitions.hex_a0.hex_a3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicUnitaryGroupProjectionsStatement
import Definitions.hex_27.hex_9e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHaarMeasureStatement
import Definitions.hex_3a.hex_27.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteAdelesLocalRingTotallyRealStatement
import Definitions.hex_06.hex_03.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRingStatement
import Definitions.hex_5f.hex_68.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GramFiberMeasuresContinuityStatement
import Definitions.hex_df.hex_be.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GramFiberMeasuresInvariantStatement
import Definitions.hex_2f.hex_e7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicTupleCompactSetsStatement
import Definitions.hex_f5.hex_76.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GramMatrixLocalGlobalStatement
import Definitions.hex_d6.hex_49.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicTupleProjectionsStatement
import Definitions.hex_d6.hex_54.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesLocallyCompactSecondCountableStatement
import Definitions.hex_1f.hex_61.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicUnitaryGroupLocallyCompactStatement
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_db.hex_3b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_WittExtensionArtinianRingStatement
import Definitions.hex_4a.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PiDens
import Definitions.hex_f3.hex_6b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelWeilOrbitalMeasure
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_85.hex_f3.Thm_GlobalTheory_CompanionTheory_SW_RingDiag_bd_succ_succ
import Theorems.hex_5b.hex_cd.Thm_GlobalTheory_CompanionTheory_SW_RingDiag_bd_succ_zero
import Theorems.hex_8a.hex_f6.Thm_GlobalTheory_CompanionTheory_SW_RingDiag_bd_zero_succ
import Theorems.hex_f5.hex_2c.Thm_GlobalTheory_CompanionTheory_SW_RingDiag_bd_zero_zero
import Theorems.hex_ad.hex_d0.Thm_GlobalTheory_CompanionTheory_SW_RingDiag_uni_succ_succ
import Theorems.hex_0d.hex_d9.Thm_GlobalTheory_CompanionTheory_SW_RingDiag_uni_succ_zero
import Theorems.hex_08.hex_63.Thm_GlobalTheory_CompanionTheory_SW_RingDiag_uni_zero_succ
import Theorems.hex_df.hex_cb.Thm_GlobalTheory_CompanionTheory_SW_RingDiag_uni_zero_zero
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_9c.hex_cb.Thm_GlobalTheory_T_proper_action_orbit_measure
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_a2.hex_82.Thm_PI_AprimeInfG_lintegral_fintype_prod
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CompanionTheory.SW.RingDiag.bd_succ_succ
attribute [local simp] GlobalTheory.CompanionTheory.SW.RingDiag.bd_succ_zero
attribute [local simp] GlobalTheory.CompanionTheory.SW.RingDiag.bd_zero_succ
attribute [local simp] GlobalTheory.CompanionTheory.SW.RingDiag.bd_zero_zero
attribute [local simp] GlobalTheory.CompanionTheory.SW.RingDiag.uni_succ_succ
attribute [local simp] GlobalTheory.CompanionTheory.SW.RingDiag.uni_succ_zero
attribute [local simp] GlobalTheory.CompanionTheory.SW.RingDiag.uni_zero_succ
attribute [local simp] GlobalTheory.CompanionTheory.SW.RingDiag.uni_zero_zero
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.FactS
variable {ι : Type} [Fintype ι]
  {G₀ : Type} [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀] [T2Space G₀]
  [LocallyCompactSpace G₀] [SecondCountableTopology G₀]
  {G : ι → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
  [∀ i, T2Space (G i)] [∀ i, LocallyCompactSpace (G i)] [∀ i, SecondCountableTopology (G i)]
  {W₀ : Type} [TopologicalSpace W₀] [T2Space W₀] [LocallyCompactSpace W₀]
  [SecondCountableTopology W₀] [MeasurableSpace W₀] [BorelSpace W₀]
  {W : ι → Type} [∀ i, TopologicalSpace (W i)] [∀ i, T2Space (W i)] [∀ i, LocallyCompactSpace (W i)]
  [∀ i, SecondCountableTopology (W i)] [∀ i, MeasurableSpace (W i)] [∀ i, BorelSpace (W i)]
namespace GlobalTheory.CompanionTheory.SW.FactS
theorem _root_.solution
    (a₀ : G₀ → W₀ → W₀) (a : ∀ i, G i → W i → W i)
    (hc₀ : Continuous fun p : G₀ × W₀ => a₀ p.1 p.2) (h1₀ : ∀ x, a₀ 1 x = x)
    (hm₀ : ∀ g h x, a₀ (g * h) x = a₀ g (a₀ h x))
    (hc : ∀ i, Continuous fun p : G i × W i => a i p.1 p.2) (h1 : ∀ i x, a i 1 x = x)
    (hm : ∀ i g h x, a i (g * h) x = a i g (a i h x))
    (Z₀ : Set W₀) (Z : ∀ i, Set (W i)) (hZ₀ : IsClosed Z₀) (hZ : ∀ i, IsClosed (Z i))
    (hs₀ : ∀ g, ∀ x ∈ Z₀, a₀ g x ∈ Z₀) (hs : ∀ i g, ∀ x ∈ Z i, a i g x ∈ Z i)
    (ht₀ : ∀ x ∈ Z₀, ∀ y ∈ Z₀, ∃ g, a₀ g x = y) (ht : ∀ i, ∀ x ∈ Z i, ∀ y ∈ Z i, ∃ g, a i g x = y)
    (m₀ : Measure W₀) (m : ∀ i, Measure (W i)) [IsLocallyFiniteMeasure m₀]
    [∀ i, IsLocallyFiniteMeasure (m i)]
    (hi₀ : ∀ g, m₀.map (a₀ g) = m₀) (hi : ∀ i g, (m i).map (a i g) = m i)
    (hz₀ : m₀ Z₀ᶜ = 0) (hz : ∀ i, m i (Z i)ᶜ = 0)
    (hn₀ : Z₀.Nonempty → m₀ ≠ 0) (hn : ∀ i, (Z i).Nonempty → m i ≠ 0)
    (P : Measure (W₀ × ∀ i, W i)) [IsLocallyFiniteMeasure P]
    (hP : ∀ (g₀ : G₀) (g : ∀ i, G i),
      P.map (fun x => (a₀ g₀ x.1, fun i => a i (g i) (x.2 i))) = P)
    (hPZ : P (Z₀ ×ˢ Set.univ.pi Z)ᶜ = 0) :
    ∃ c : ℝ≥0, ∀ (f₀ : W₀ → ℝ≥0∞) (f : ∀ i, W i → ℝ≥0∞), Measurable f₀ →
      (∀ i, Measurable (f i)) →
      ∫⁻ x, f₀ x.1 * ∏ i, f i (x.2 i) ∂P =
        (c : ℝ≥0∞) * ((∫⁻ x, f₀ x ∂m₀) * ∏ i, ∫⁻ x, f i x ∂(m i)) := by
  classical
  have hmeas₀ : ∀ g, Measurable (a₀ g) := fun g =>
    (hc₀.comp (Continuous.prodMk_right g)).measurable
  have hmeas : ∀ i g, Measurable (a i g) := fun i g =>
    ((hc i).comp (Continuous.prodMk_right g)).measurable
  by_cases hne : (Z₀ ×ˢ Set.univ.pi Z).Nonempty
  · obtain ⟨⟨x₀, x⟩, hx₀, hx⟩ := hne
    have hxi : ∀ i, x i ∈ Z i := fun i => hx i (Set.mem_univ i)
    letI : MeasurableSpace (G₀ × ∀ i, G i) := borel _
    haveI : BorelSpace (G₀ × ∀ i, G i) := ⟨rfl⟩
    have hνinv : ∀ g : G₀ × ∀ i, G i,
        (m₀.prod (Measure.pi m)).map
          (fun x => (a₀ g.1 x.1, fun i => a i (g.2 i) (x.2 i))) = m₀.prod (Measure.pi m) := by
      intro g
      have hp : Measurable fun z : ∀ i, W i => fun i => a i (g.2 i) (z i) :=
        measurable_pi_lambda _ fun i => (hmeas i (g.2 i)).comp (measurable_pi_apply i)
      have e := Measure.map_prod_map m₀ (Measure.pi m) (hmeas₀ g.1) hp
      have e2 : (Measure.pi m).map (fun z i => a i (g.2 i) (z i)) = Measure.pi m := by
        have : ∀ i, SigmaFinite ((m i).map (a i (g.2 i))) := fun i => by
          rw [hi i]; infer_instance
        rw [Measure.pi_map_pi (fun i => (hmeas i (g.2 i)).aemeasurable)]
        simp only [hi]
      rw [e2, hi₀] at e
      exact e.symm
    have hνZ : (m₀.prod (Measure.pi m)) (Z₀ ×ˢ Set.univ.pi Z)ᶜ = 0 := by
      have A : ∀ᵐ y ∂(m₀.prod (Measure.pi m)), y.1 ∈ Z₀ :=
        Measure.quasiMeasurePreserving_fst.ae (measure_eq_zero_iff_ae_notMem.mp hz₀ |>.mono fun y h => by simpa using h)
      have B : ∀ᵐ y ∂(m₀.prod (Measure.pi m)), ∀ i, y.2 i ∈ Z i := by
        rw [ae_all_iff]
        intro i
        have B1 : ∀ᵐ z ∂(Measure.pi m), z i ∈ Z i :=
          (Measure.quasiMeasurePreserving_eval m i).ae
            (measure_eq_zero_iff_ae_notMem.mp (hz i) |>.mono fun y h => by simpa using h)
        exact Measure.quasiMeasurePreserving_snd.ae B1
      have := A.and B
      refine measure_eq_zero_iff_ae_notMem.mpr (this.mono fun y hy => ?_)
      simpa using (show y ∈ Z₀ ×ˢ Set.univ.pi Z from ⟨hy.1, fun i _ => hy.2 i⟩)
    have hνne : m₀.prod (Measure.pi m) ≠ 0 := by
      intro h0
      have e1 : (m₀.prod (Measure.pi m)) (Set.univ ×ˢ Set.univ) = 0 := by rw [h0]; simp
      rw [Measure.prod_prod, Measure.pi_univ, mul_eq_zero, Finset.prod_eq_zero_iff] at e1
      rcases e1 with e1 | ⟨i, -, e1⟩
      · exact hn₀ ⟨x₀, hx₀⟩ (Measure.measure_univ_eq_zero.mp e1)
      · exact hn i ⟨x i, hxi i⟩ (Measure.measure_univ_eq_zero.mp e1)
    obtain ⟨c, hcP⟩ := GlobalTheory.T.proper_action_orbit_measure (G₀ × ∀ i, G i) (W₀ × ∀ i, W i)
      (fun g x => (a₀ g.1 x.1, fun i => a i (g.2 i) (x.2 i)))
      (by
        refine Continuous.prodMk ?_ (continuous_pi fun i => ?_)
        · exact hc₀.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))
        · exact (hc i).comp ((((continuous_apply i).comp continuous_snd).comp continuous_fst).prodMk
            ((continuous_apply i).comp (continuous_snd.comp continuous_snd))))
      (by intro y; ext <;> simp [h1₀, h1])
      (by intro g h y; ext <;> simp [hm₀, hm])
      (Z₀ ×ˢ Set.univ.pi Z) (hZ₀.prod (isClosed_set_pi fun i _ => hZ i))
      (fun g y hy => ⟨hs₀ _ _ hy.1, fun i _ => hs i _ _ (hy.2 i (Set.mem_univ i))⟩)
      (fun y hy y' hy' => by
        obtain ⟨g₀, e₀⟩ := ht₀ _ hy.1 _ hy'.1
        choose g e using fun i => ht i _ (hy.2 i (Set.mem_univ i)) _ (hy'.2 i (Set.mem_univ i))
        exact ⟨(g₀, g), Prod.ext e₀ (funext e)⟩)
      P (m₀.prod (Measure.pi m)) inferInstance inferInstance hPZ hνZ (fun g => hP g.1 g.2) hνinv hνne
    refine ⟨c, fun f₀ f hf₀ hf => ?_⟩
    rw [hcP, lintegral_smul_measure,
      lintegral_prod_mul (f := f₀) (g := fun z : ∀ i, W i => ∏ i, f i (z i)) hf₀.aemeasurable
        (Finset.measurable_prod _ fun i _ => (hf i).comp (measurable_pi_apply i)).aemeasurable,
      PI.AprimeInfG.lintegral_fintype_prod f hf]
    rfl
  · have hemp : Z₀ ×ˢ Set.univ.pi Z = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hP0 : P = 0 := by
      rw [hemp, Set.compl_empty] at hPZ
      exact Measure.measure_univ_eq_zero.mp hPZ
    refine ⟨0, fun f₀ f _ _ => ?_⟩
    simp [hP0]
end GlobalTheory.CompanionTheory.SW.FactS
