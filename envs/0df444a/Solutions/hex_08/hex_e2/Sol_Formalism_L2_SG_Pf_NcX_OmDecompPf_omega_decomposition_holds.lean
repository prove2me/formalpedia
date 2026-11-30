-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcX.OmDecompPf.omega_decomposition_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:14:22.176209+00:00
-- url     : https://prove2.me/submissions/1d9eb221-ec1c-4232-834a-c317c707c464

import Mathlib
import Definitions.hex_67.hex_5a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXSplitSk
import Definitions.hex_34.hex_e5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_RestrProdSt
import Definitions.hex_45.hex_ae.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_RestrProdA
import Definitions.hex_a6.hex_8c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_RestrProdG
import Definitions.hex_85.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_RpAbsHolds
import Definitions.hex_57.hex_33.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_RPGlue
import Definitions.hex_b8.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_FiniteOnCompacts
import Definitions.hex_ad.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_DetAdm
import Definitions.hex_44.hex_e4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_TopoNuFin
import Definitions.hex_30.hex_e9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_TopoMeas
import Definitions.hex_84.hex_d0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_AdmCpt
import Definitions.hex_7f.hex_15.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXOmDecomp
import Theorems.hex_1f.hex_55.Thm_Formalism_L2_SG_Pf_NcX_OmDecompPf_projV_ext
import Theorems.hex_30.hex_56.Thm_Formalism_L2_SG_Pf_NcX_OmDecompPf_finCpt_of_int
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a9.hex_83.Thm_PI_VolStabW_DeterminantAdmissible_detAdm_gen
import Theorems.hex_97.hex_0c.Thm_PI_VolStabW_PositiveNearLattice_continuous_projFin
import Theorems.hex_81.hex_59.Thm_PI_VolStabW_PositiveNearLattice_continuous_projInf
import Theorems.hex_ae.hex_ee.Thm_PI_VolStabW_PositiveNearLattice_isClopen_latV
import Theorems.hex_a4.hex_7a.Thm_PI_VolStabW_PositiveNearLattice_isSB_latV
import Theorems.hex_e7.hex_85.Thm_PI_VolStabW_RestrProdA_latCofin_holds
import Theorems.hex_29.hex_e1.Thm_PI_VolStabW_RestrProdA_rpTail_holds
import Theorems.hex_f4.hex_8a.Thm_PI_VolStabW_TopoMeas_measurable_adm
import Theorems.hex_7f.hex_4e.Thm_PI_VolStabW_rpAbs_holds
import Theorems.hex_37.hex_8e.Thm_PI_VolStabW_rpFib_holds
import Theorems.hex_7a.hex_d9.Thm_PI_VolStabW_rpGlue_holds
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcX Formalism.L2.SG.Pf.NcX.OmDecompPf
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.Volumes Formalism.L2.SG.LocVol
  NumberField IsDedekindDomain MeasureTheory Filter Topology
open Formalism.L2.SG.Pf.NcX.SplitSk
open PI.VolStabW.PositiveNearLattice PI.VolStabW.TopoNuFin
open scoped TensorProduct ENNReal
namespace Formalism.L2.SG.Pf.NcX.OmDecompPf
theorem _root_.solution : OmDecomp := by
  intro F E _ _ _ _ _ σ n J ψ a X0 hT νX hStd hdet ha hn hSWa hSWc hOm μinf νinf fibInf hμ hν hfib
  classical
  have : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite ℚ F E
  set TI := hermOf (Ainf F) σ (gramE σ J X0) hT with hTI

  have hA1 := hOm.2.2 μinf hμ
  have hA2 := hA1.2 νinf hν
  obtain ⟨μv, hμv⟩ := hA2.1
  have hA3 := hA2.2 μv hμv
  obtain ⟨νv, hνv⟩ := hA3.1
  have hA4 := hA3.2 νv hνv
  have hA5 := hA4.2 fibInf hfib
  obtain ⟨fibV, hfv⟩ := hA5.1
  have hQ := hA5.2 fibV hfv
  have cF := PI.VolStabW.rpFib_holds F E σ hStd.1 n J hStd.2.1 hSWa hSWc a ha hn X0 hT hdet
  obtain ⟨hsfI, hintI⟩ := cF.1 μinf νinf fibInf hfib
  have hFv := fun v => cF.2 v (μv v) (νv v) (fibV v) (hfv v)
  have hSB : ∀ v (Φ : (Fin a → Fin n → Fv F v ⊗[F] E) → ℂ), IsSB Φ →
      Integrable Φ (fibV v (hermOf (Fv F v) σ (gramE σ J X0) hT)) :=
    fun v Φ h => (hFv v).2 Φ h.1.continuous h.2
  let b := Module.finBasis F E
  have hmult : ∀ (Φf : (Fin a → Fin n → Af F ⊗[F] E) → ℂ)
      (Φv : ∀ v : HeightOneSpectrum (𝓞 F), (Fin a → Fin n → Fv F v ⊗[F] E) → ℂ),
      IsPureFin b Φf Φv →
      Multipliable (fun v => ∫ X, Φv v X ∂(fibV v (hermOf (Fv F v) σ (gramE σ J X0) hT))) :=
    fun Φf Φv hp => (hQ _ b 0 0 Φf Φv continuous_const HasCompactSupport.zero hp
      (fun X => by simp)).2.1
  have hνXfin : ∀ K, IsCompact K → νX K < ⊤ :=
    fun K hK => finCpt_of_int σ J νX (fun d b Φ Φinf Φf Φv h1 h2 h3 h4 => (hQ d b Φ Φinf Φf Φv h1 h2 h3 h4).1) K hK
  rcases PI.VolStabW.RestrProdA.rpTail_holds F E σ hStd.1 n J hStd.2.1 hSWa hSWc a ha hn X0 hT hdet
      fibV _ b hSB hmult with ⟨v0, hv0⟩ | hconv
  ·
    have hν0 : νX = 0 := by
      refine PI.VolStabW.DeterminantAdmissible.detAdm_gen νX 0 hνXfin (fun K _ => by simp) ?_
      rintro Φ ⟨d', b', Φinf, Φf, Φv, hc1, hc2, hp, hpr⟩
      obtain ⟨-, -, hEq⟩ := hQ d' b' Φ Φinf Φf Φv hc1 hc2 hp hpr
      have h0 : HasProd (fun v => ∫ X, Φv v X ∂(fibV v (hermOf (Fv F v) σ (gramE σ J X0) hT))) 0 :=
        hasProd_zero_of_exists_eq_zero ⟨v0, hv0 _ (hp.1 v0)⟩
      rw [hEq, h0.tprod_eq, mul_zero, integral_zero_measure]
    refine ⟨0, fun A S _ => ?_⟩
    rw [hν0]
    simp
  · let W : HeightOneSpectrum (𝓞 F) → Type := fun v => Fin a → Fin n → Fv F v ⊗[F] E
    let m : ∀ v, Measure (W v) := fun v => fibV v (hermOf (Fv F v) σ (gramE σ J X0) hT)
    have : ∀ v, SigmaFinite (m v) := fun v => (hFv v).1
    have := hsfI
    have hLm : ∀ v, MeasurableSet (latV (M := n) (n := a) b v) := fun v =>
      (isClopen_latV b v a n).isOpen.measurableSet
    have hLf : ∀ v, m v (latV b v) ≠ ⊤ := fun v => by
      have h := hSB v _ (isSB_latV b v a n)
      rw [integrable_indicator_iff (hLm v)] at h
      exact (((integrableOn_const_iff (C := (1 : ℂ))).1 h).resolve_left (by simp)).ne
    obtain ⟨ρ, hρsf, hρgood, hρmarg, hρint⟩ :=
      PI.VolStabW.rpAbs_holds (HeightOneSpectrum (𝓞 F)) W m (fun v => latV b v) hLm hLf hconv
    have := hρsf
    obtain ⟨Γ, hΓm, hΓ⟩ := PI.VolStabW.rpGlue_holds F E n a _ b
    let P : Measure ((Fin a → Fin n → Ainf F ⊗[F] E) × ∀ v, W v) := (fibInf TI).prod ρ
    have hgood : P (Set.univ ×ˢ {x : ∀ v, W v | ¬ ∀ᶠ v in Filter.cofinite, x v ∈ latV b v}) = 0 := by
      rw [Measure.prod_prod, hρgood, mul_zero]
    have hae' : ∀ᵐ p ∂P, ∀ᶠ v in Filter.cofinite, p.2 v ∈ latV b v := by
      rw [ae_iff]
      exact measure_mono_null (fun p hp => Set.mem_prod.2 ⟨Set.mem_univ _, hp⟩) hgood

    have hν0 : ∀ (d' : ℕ) (b' : Module.Basis (Fin d') F E) (Φ : (Fin a → Fin n → AF F ⊗[F] E) → ℂ)
        (Φinf : (Fin a → Fin n → Ainf F ⊗[F] E) → ℂ) (Φf : (Fin a → Fin n → Af F ⊗[F] E) → ℂ)
        (Φv : ∀ v : HeightOneSpectrum (𝓞 F), (Fin a → Fin n → Fv F v ⊗[F] E) → ℂ),
        Continuous Φinf → HasCompactSupport Φinf → IsPureFin b' Φf Φv → IsProdInfFin Φ Φinf Φf →
        Integrable Φ (P.map Γ) ∧
        ∫ X, Φ X ∂(P.map Γ) = (∫ X, Φinf X ∂(fibInf TI)) *
          ∏' v, ∫ X, Φv v X ∂(fibV v (hermOf (Fv F v) σ (gramE σ J X0) hT)) := by
      intro d' b' Φ Φinf Φf Φv hc1 hc2 hp hpr
      have hΦm : Measurable Φ :=
        PI.VolStabW.TopoMeas.measurable_adm Φ ⟨d', b', Φinf, Φf, Φv, hc1, hc2, hp, hpr⟩
      have hf : ∀ v, Integrable (Φv v) (m v) := fun v => hSB v _ (hp.1 v)
      have hfc : ∀ᶠ v in Filter.cofinite, Φv v = (latV b v).indicator 1 :=
        (hp.2.1.and (PI.VolStabW.RestrProdA.latCofin_holds F E a n d' _ b' b)).mono
          fun v h => h.1.trans (by rw [h.2])
      obtain ⟨hIρ, hHP⟩ := hρint Φv hf hfc
      have hae : (fun p => Φ (Γ p)) =ᵐ[P] fun p => Φinf p.1 * ∏ᶠ v, Φv v (p.2 v) := by
        filter_upwards [hae'] with p hp'
        obtain ⟨e1, e2⟩ := hΓ p hp'
        rw [hpr (Γ p), hp.2.2 (projFin (Γ p)), e1]
        congr 1
        exact finprod_congr fun v => by rw [e2 v]
      have hPI : Integrable (fun p : _ × (∀ v, W v) => Φinf p.1 * ∏ᶠ v, Φv v (p.2 v)) P :=
        (hintI Φinf hc1 hc2).mul_prod hIρ
      refine ⟨(integrable_map_measure hΦm.aestronglyMeasurable hΓm.aemeasurable).2
        (hPI.congr hae.symm), ?_⟩
      rw [integral_map hΓm.aemeasurable hΦm.aestronglyMeasurable, integral_congr_ae hae,
        integral_prod_mul (fun y => Φinf y) (fun x : ∀ v, W v => ∏ᶠ v, Φv v (x v)),
        ← hHP.tprod_eq]
    have hνeq : νX = P.map Γ := by
      refine PI.VolStabW.DeterminantAdmissible.detAdm_gen νX (P.map Γ) hνXfin
        (finCpt_of_int σ J (P.map Γ) fun d b Φ Φinf Φf Φv h1 h2 h3 h4 =>
          (hν0 d b Φ Φinf Φf Φv h1 h2 h3 h4).1) ?_
      rintro Φ ⟨d', b', Φinf, Φf, Φv, hc1, hc2, hp, hpr⟩
      rw [(hQ d' b' Φ Φinf Φf Φv hc1 hc2 hp hpr).2.2, (hν0 d' b' Φ Φinf Φf Φv hc1 hc2 hp hpr).2]

    let G : (∀ v, W v) → (Fin a → Fin n → Af F ⊗[F] E) := fun x => projFin (Γ (0, x))
    have hGm : Measurable G :=
      (continuous_projFin b).measurable.comp (hΓm.comp measurable_prodMk_left)
    have hΓG : ∀ p : (Fin a → Fin n → Ainf F ⊗[F] E) × (∀ v, W v),
        (∀ᶠ v in Filter.cofinite, p.2 v ∈ latV b v) → projInf (Γ p) = p.1 ∧ projFin (Γ p) = G p.2 := by
      intro p hp
      refine ⟨(hΓ p hp).1, projV_ext b fun v => ?_⟩
      rw [(hΓ p hp).2 v]
      exact ((hΓ (0, p.2) hp).2 v).symm
    have hρae : ∀ᵐ y ∂ρ, ∀ᶠ v in Filter.cofinite, y v ∈ latV b v := by
      rw [ae_iff]; exact hρgood
    refine ⟨ρ.map G, fun A S hS => ?_⟩
    rw [Measure.map_apply hGm hS, hνeq]
    set c := ∫⁻ z, A z ∂(fibInf (hermOf (Ainf F) σ (gramE σ J X0) hT)) with hcdef
    set I : (Fin a → Fin n → AF F ⊗[F] E) → ℝ≥0∞ := fun y => A (projInf y) * S.indicator 1 (projFin y)
      with hIdef
    apply le_antisymm
    · obtain ⟨h, hhm, hhle, hheq⟩ := exists_measurable_le_lintegral_eq (P.map Γ) I
      rw [hheq, lintegral_map hhm hΓm, lintegral_prod_symm (fun z => h (Γ z)) (hhm.comp hΓm).aemeasurable]
      calc ∫⁻ y, ∫⁻ x, h (Γ (x, y)) ∂(fibInf TI) ∂ρ ≤ ∫⁻ y, (G ⁻¹' S).indicator (fun _ => c) y ∂ρ := by
            refine lintegral_mono_ae ?_
            filter_upwards [hρae] with y hy
            have hxy := fun x => hΓG (x, y) hy
            by_cases hyS : G y ∈ S
            · rw [Set.indicator_of_mem (show y ∈ G ⁻¹' S from hyS)]
              refine lintegral_mono fun x => ?_
              calc h (Γ (x, y)) ≤ I (Γ (x, y)) := hhle _
                _ = A x := by
                  simp only [hIdef, (hxy x).1, (hxy x).2, Set.indicator_of_mem hyS, Pi.one_apply, mul_one]
            · rw [Set.indicator_of_notMem (show y ∉ G ⁻¹' S from hyS)]
              refine le_of_eq (lintegral_eq_zero_iff' ?_ |>.2 ?_) |>.trans (le_refl _)
              · exact (hhm.comp (hΓm.comp measurable_prodMk_right)).aemeasurable
              · refine Filter.Eventually.of_forall fun x => ?_
                have := hhle (Γ (x, y))
                simp only [hIdef, (hxy x).1, (hxy x).2, Set.indicator_of_notMem hyS, mul_zero] at this
                exact le_antisymm this (zero_le')
        _ = c * ρ (G ⁻¹' S) := lintegral_indicator_const (hGm hS) c
        _ = ρ (G ⁻¹' S) * c := mul_comm _ _
    · by_cases hc0 : c = 0
      · rw [hc0, mul_zero]; exact zero_le'
      obtain ⟨A', hA'm, hA'le, hA'eq⟩ := exists_measurable_le_lintegral_eq (fibInf TI) A
      have hIm : Measurable (fun y : Fin a → Fin n → AF F ⊗[F] E =>
          A' (projInf y) * S.indicator 1 (projFin y)) :=
        (hA'm.comp (continuous_projInf b).measurable).mul
          ((measurable_one.indicator hS).comp (continuous_projFin b).measurable)
      calc ρ (G ⁻¹' S) * c = (∫⁻ x, A' x ∂(fibInf TI)) * ∫⁻ y, (G ⁻¹' S).indicator 1 y ∂ρ := by
            rw [lintegral_indicator_one (hGm hS), ← hA'eq, mul_comm]
        _ = ∫⁻ p, A' p.1 * (G ⁻¹' S).indicator 1 p.2 ∂P :=
            (lintegral_prod_mul hA'm.aemeasurable (measurable_one.indicator (hGm hS)).aemeasurable).symm
        _ = ∫⁻ p, (fun y => A' (projInf y) * S.indicator 1 (projFin y)) (Γ p) ∂P := by
            refine lintegral_congr_ae ?_
            filter_upwards [hae'] with p hp
            obtain ⟨e1, e2⟩ := hΓG p hp
            simp only [e1, e2]
            rfl
        _ = ∫⁻ y, A' (projInf y) * S.indicator 1 (projFin y) ∂(P.map Γ) := (lintegral_map hIm hΓm).symm
        _ ≤ ∫⁻ y, I y ∂(P.map Γ) := lintegral_mono fun y => by
            simp only [hIdef]
            gcongr
            exact hA'le _
end Formalism.L2.SG.Pf.NcX.OmDecompPf
