-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PotUnr.isdRJ_zero_of_trivial_on_open_inertia
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:28:50.444551+00:00
-- url     : https://prove2.me/submissions/a8ae8c46-e04f-4455-a827-8b16a8d971f2

import Mathlib
import Definitions.hex_98.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterDeRham_3b9264f2cb74b969
import Definitions.hex_20.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_DeRhamJacobian_IsdRJ
import Definitions.hex_57.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedIsCrysAndJumpEqZero
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamComponentsCrystallineLettersFinrank
import Definitions.hex_35.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictCrystallineDeRhamFiniteExt
import Definitions.hex_43.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDeRhamOfIsCrystallineSpan
import Definitions.hex_b6.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodDataComparison
import Definitions.hex_b3.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DeRhamJumpDescent
import Definitions.hex_ef.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedCharIsCrystallineHodgeTateZero
import Definitions.hex_f6.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedCharactersDeRhamJumpZero
import Theorems.hex_d1.hex_9d.Thm_GlobalTheory_CompanionTheory_PotUnr_crys_line
import Theorems.hex_fb.hex_61.Thm_GlobalTheory_CompanionTheory_PotUnr_fil_line
import Theorems.hex_0c.hex_fc.Thm_GlobalTheory_CompanionTheory_PotUnr_multV_of_fil
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_8f.hex_b4.Thm_GlobalTheory_DRFil_actVdR_tmul
import Theorems.hex_d5.hex_23.Thm_GlobalTheory_DRFil_isDR_of_isCrys
import Theorems.hex_53.hex_47.Thm_GlobalTheory_DRFil_mem_DdR
import Theorems.hex_ee.hex_50.Thm_GlobalTheory_DeRhamCompare_co_tmul
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e1.hex_2e.Thm_GlobalTheory_JumpDescent_FilV_eq
import Theorems.hex_c0.hex_27.Thm_GlobalTheory_JumpDescent_actVdR_comp
import Theorems.hex_1a.hex_a5.Thm_GlobalTheory_JumpDescent_mem_DdR
import Theorems.hex_6b.hex_d6.Thm_GlobalTheory_Per_CrisDR_isDR_of_isCrys
import Theorems.hex_4d.hex_8a.Thm_GlobalTheory_Per_TiedRestrict_restrict_crys_deRham
import Theorems.hex_d0.hex_2b.Thm_GlobalTheory_Pst_Induces_valuation_lt_one_iff
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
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
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.DRFil.actVdR_tmul
attribute [local simp] GlobalTheory.DeRhamCompare.co_tmul
attribute [local simp] GlobalTheory.Pst.actSt_C
attribute [local simp] GlobalTheory.Pst.actSt_X
attribute [local simp] GlobalTheory.Pst.monSt_apply
attribute [local simp] GlobalTheory.Pst.phiSt_C
attribute [local simp] GlobalTheory.Pst.phiSt_X
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PotUnr
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module GlobalTheory.UnramifiedCrys GlobalTheory.Cyc
open scoped Topology
variable {l : ℕ} [Fact l.Prime]
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal
set_option maxHeartbeats 3200000
open scoped Classical
namespace GlobalTheory.CompanionTheory.PotUnr
theorem _root_.solution :
    ∀ {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] {l : ℕ} [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), Nonempty (LocTied l P AI) →
    ∀ (w : HeightOneSpectrum (𝓞 E)) (A : ValuationSubring Ω), IsPlaceOver A w →
    ∀ (O : Type) [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O] (Bw : LocBridge l E Ω (Dec (F := E) A) O),
      GlobalTheory.Pst.Induces Bw →
    ∀ (LL' : FinExt l), Bw.LL.1 ≤ LL'.1 → ∀ (ψ : ↥(Dec (F := E) A) →* (↥LL'.1)ˣ),
      Continuous (fun g => ((ψ g : ↥LL'.1) : Qbar l)) → (∀ g, ‖((ψ g : ↥LL'.1) : Qbar l)‖ = 1) →
      ∀ V : Subgroup (G E Ω), IsOpen (V : Set (G E Ω)) →
      (∀ σ : ↥(Dec (F := E) A), (σ : G E Ω) ∈ V → (σ : G E Ω) ∈ Ine (F := E) A → ψ σ = 1) →
      PositivityTheory.HodgeLocalCharacter.HLC.IsdRJ Bw P LL' ψ 0 := by
  intro E Ω _ _ _ _ _ l _ P AI hT w A hA O _ _ _ Bw hInd LL' hle ψ hcont hnorm V hV hVI
  obtain ⟨Ti⟩ := hT
  have hK : ∃ (K' : FinExt l) (h : Bw.Kw.1 ≤ K'.1), ∀ g : ↥(GK K'),
      ((Bw.e.symm (Subgroup.inclusion (GK_le h) g) : ↥(Dec (F := E) A)) : G E Ω) ∈ V := by
    have hU : IsOpen {g : ↥(GK Bw.Kw) | ((Bw.e.symm g : ↥(Dec (F := E) A)) : G E Ω) ∈ V} :=
      hV.preimage (continuous_subtype_val.comp Bw.e_symm_cont)
    obtain ⟨U', hU', hUU'⟩ := isOpen_induced_iff.1 hU
    have h1 : (1 : GQ l) ∈ U' := by
      have : (1 : ↥(GK Bw.Kw)) ∈ Subtype.val ⁻¹' U' := by
        rw [hUU']
        change ((Bw.e.symm 1 : ↥(Dec (F := E) A)) : G E Ω) ∈ V
        rw [map_one]
        exact V.one_mem
      exact this
    obtain ⟨F, hF, hsub⟩ := (krullTopology_mem_nhds_one_iff ℚ_[l] (Om l) _).1 (hU'.mem_nhds h1)
    haveI := Bw.Kw.2
    let K' : FinExt l := ⟨Bw.Kw.1 ⊔ F, IntermediateField.finiteDimensional_sup _ _⟩
    have hKK' : Bw.Kw.1 ≤ K'.1 := le_sup_left
    refine ⟨K', hKK', fun g => ?_⟩
    have hg : (g : GQ l) ∈ U' :=
      hsub (GK_le (K := ⟨F, hF⟩) (K' := K') (le_sup_right : F ≤ K'.1) g.2)
    have : (Subgroup.inclusion (GK_le hKK') g) ∈ (Subtype.val ⁻¹' U' : Set ↥(GK Bw.Kw)) := hg
    rw [hUU'] at this
    exact this
  obtain ⟨K', hKK', hK'⟩ := hK
  let μh : ↥(GK Bw.Kw) →* (↥LL'.1)ˣ := ψ.comp Bw.e.symm.toMonoidHom
  let ρ := Bw.repE LL' ((PositivityTheory.HodgeLocalCharacter.HLC.toGL1 ↥LL'.1).comp ψ)
  let i : ↥(GK K') →* ↥(GK Bw.Kw) := Subgroup.inclusion (GK_le hKK')
  have hμc : Continuous fun g => ((μh g : (↥LL'.1)ˣ) : ↥LL'.1) :=
    continuous_induced_rng.2 (hcont.comp Bw.e_symm_cont)
  have hρ : ∀ g x, ρ g x = ((μh g : (↥LL'.1)ˣ) : ↥LL'.1) • x := by
    intro g x
    funext k
    fin_cases k
    simp [ρ, μh, LocBridge.repE, PositivityTheory.HodgeLocalCharacter.HLC.toGL1, Matrix.mulVec, dotProduct]
  have hIK : IK K' ≤ (μh.comp i).ker := by
    refine (Subgroup.closure_le _).2 fun g hg => ?_
    refine hVI (Bw.e.symm (i g)) (hK' g) ⟨(Bw.e.symm (i g)).2, fun x hx => ?_⟩
    rw [hInd.valuation_lt_one_iff, map_sub, ← Bw.e_comm, MulEquiv.apply_symm_apply]
    exact hg _ ((hInd x).1 ((A.valuation_le_one_iff x).1 hx))
  have hI : ∀ g ∈ IK K', ((μh (i g) : (↥LL'.1)ˣ) : ↥LL'.1) = 1 := fun g hg => by
    have : μh (i g) = 1 := hIK hg
    rw [this, Units.val_one]
  have hc' : Continuous fun g => ((μh (i g) : (↥LL'.1)ˣ) : ↥LL'.1) :=
    hμc.comp (continuous_induced_rng.2 continuous_subtype_val)
  have hO : ∀ g, ((μh (i g) : (↥LL'.1)ˣ) : ↥LL'.1) ∈ OL LL' := fun g =>
    GlobalTheory.UnramifiedChar.val_mem_OL Bw.Kw LL' μh hμc (i g)
  have hρ' : ∀ g x, (ρ.comp i) g x = ((μh (i g) : (↥LL'.1)ˣ) : ↥LL'.1) • x := fun g x => hρ (i g) x
  have hcr := crys_line P AI Ti K' LL' (ρ.comp i) _ hρ' hc' hO hI
  have hdr' := (GlobalTheory.Per.CrisDR.isDR_of_isCrys l P AI Ti K' LL' _ (ρ.comp i) hcr).1
  have hdr : IsDR (P.PD Bw.Kw) ρ :=
    ((GlobalTheory.Per.TiedRestrict.restrict_crys_deRham l P AI Ti Bw.Kw K' LL' hKK' _ ρ).2).2 hdr'
  have hup : ∀ y ∈ DdR (P.PD Bw.Kw) ρ, y ∈ DdR (P.PD K') (ρ.comp i) := fun y hy =>
    (GlobalTheory.JumpDescent.mem_DdR P K' _ y).2 fun g => by
      rw [GlobalTheory.JumpDescent.actVdR_comp P hKK']
      exact (GlobalTheory.JumpDescent.mem_DdR P Bw.Kw _ y).1 hy _
  have hf := fun y hy => fil_line P AI Ti K' LL' (ρ.comp i) _ hρ' hc' hO hI y (hup y hy)
  have h0 : ∀ y ∈ DdR (P.PD Bw.Kw) ρ,
      y ∈ FilV (P.PD Bw.Kw) (LL := ↥LL'.1) (V := Fin 1 → ↥LL'.1) 0 := fun y hy => by
    rw [← GlobalTheory.JumpDescent.FilV_eq P Bw.Kw K' 0]
    exact (hf y hy).1
  have h1 : ∀ y ∈ DdR (P.PD Bw.Kw) ρ,
      y ∈ FilV (P.PD Bw.Kw) (LL := ↥LL'.1) (V := Fin 1 → ↥LL'.1) 1 → y = 0 := fun y hy h => by
    rw [← GlobalTheory.JumpDescent.FilV_eq P Bw.Kw K' 1] at h
    exact (hf y hy).2 h
  refine ⟨?_, fun τ' a => ?_⟩
  · have h2 := hdr
    unfold IsDR at h2
    unfold LocBridge.IsdRE
    simpa using h2
  · exact multV_of_fil P AI Ti Bw.Kw LL' ρ hdr h0 h1 τ' a
end GlobalTheory.CompanionTheory.PotUnr
