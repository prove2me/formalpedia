-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DeRhamChar.multV_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:29:34.7309+00:00
-- url     : https://prove2.me/submissions/4c20d633-3e9f-47bc-9b64-7f9f5609f965

import Mathlib
import Definitions.hex_98.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterDeRham_3b9264f2cb74b969
import Definitions.hex_20.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_DeRhamJacobian_IsdRJ
import Definitions.hex_0a.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyClosedOfDictClosed
import Definitions.hex_8c.hex_b8.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_LocTied6
import Definitions.hex_c3.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitDetEmbMat
import Definitions.hex_75.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneNotMemFilOne
import Theorems.hex_b9.hex_0c.Thm_GlobalTheory_CompanionTheory_DeRhamChar_tw_apply
import Theorems.hex_6c.hex_ef.Thm_GlobalTheory_CompanionTheory_DeRhamChar_mem_DdRE_coord
import Theorems.hex_45.hex_88.Thm_GlobalTheory_CompanionTheory_DeRhamChar_mem_filV_coord
import Theorems.hex_4e.hex_54.Thm_GlobalTheory_CompanionTheory_DeRhamChar_one_notMem_fil_one
import Theorems.hex_35.hex_d9.Thm_GlobalTheory_CompanionTheory_DeRhamChar_block_of_ne
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5d.hex_80.Thm_GlobalTheory_CompanionTheory_DeRhamChar_ev_coordInv
import Theorems.hex_f9.hex_b4.Thm_GlobalTheory_CompanionTheory_DeRhamChar_ev_injective
import Theorems.hex_23.hex_04.Thm_GlobalTheory_CompanionTheory_DeRhamChar_ev_smul
import Theorems.hex_5b.hex_83.Thm_GlobalTheory_CompanionTheory_DeRhamChar_ev_tmul
import Theorems.hex_d3.hex_56.Thm_GlobalTheory_CompanionTheory_DeRhamChar_exists_gen
import Theorems.hex_94.hex_9e.Thm_GlobalTheory_CompanionTheory_DeRhamChar_multV_of_gen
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
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CompanionTheory.DeRhamChar.ev_tmul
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
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap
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


attribute [local simp] GlobalTheory.CompanionTheory.DeRhamChar.tw_apply

set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DeRhamChar
open Module TensorProduct Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Cmp.JumpDict GlobalTheory.Cmp.SmallJumps
open scoped Classical
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL Om : Type} [Field LL] [Algebra Qp LL] [Field Om] [Algebra Qp Om] [Algebra Om BdR]
    [IsScalarTower Qp Om BdR]
    (act : G →* (Om ≃ₐ[Qp] Om))
variable [FiniteDimensional Qp LL] [Algebra.IsSeparable Qp LL] [IsAlgClosed Om]
namespace GlobalTheory.CompanionTheory.DeRhamChar
theorem _root_.solution [IsDomain BdR] (κ : K →ₐ[Qp] Om)
    (hK : ∀ c : K, algebraMap K BdR c = algebraMap Om BdR (κ c))
    (hact : ∀ g x, PD.actdR g (algebraMap Om BdR x) = algebraMap Om BdR (act g x))
    (hfix : ∀ g c, act g (κ c) = κ c)
    (hOm : ∀ x : Om, algebraMap Om BdR x ∈ PD.Fil 0)
    (hval : ∀ (a : ℤ) (x : BdR), x ∈ PD.Fil a → x ∉ PD.Fil (a + 1) → ∃ y ∈ PD.Fil (-a), x * y = 1)
    {ρ ρ' : Representation LL G (Fin 1 → LL)} {χ χ' : G →* LLˣ}
    (hρ : ∀ g v, ρ g v = ((χ g : LLˣ) : LL) • v) (hρ' : ∀ g v, ρ' g v = ((χ' g : LLˣ) : LL) • v)
    (hχ : ∀ g, (χ g : LL) * (χ' g : LL) = 1) (τ : K →ₐ[Qp] LL)
    (htrans : ∀ σ σ' : LL →ₐ[Qp] Om, σ.comp τ = κ → σ'.comp τ = κ → ∃ g, ∀ x, act g (σ x) = σ' x)
    (J : ℤ) (h : ∀ a, multV PD ρ τ a = if a = J then 1 else 0) (a : ℤ) :
    multV PD ρ' τ a = if a = -J then 1 else 0 := by
  obtain ⟨z, hzE, hgen, hz1, hz2⟩ := exists_gen PD ρ τ J h
  obtain ⟨hI, hE⟩ := (mem_DdRE_coord PD act hact hρ τ z).1 hzE
  set f : (LL →ₐ[Qp] Om) → BdR := fun σ => ev σ z with hf
  have hzero : ∀ σ, ¬ σ.comp τ = κ → f σ = 0 := fun σ hσ => by
    by_contra h0
    exact hσ (block_of_ne hK hE h0)
  have htw : ∀ g (σ : LL →ₐ[Qp] Om), (tw act g σ).comp τ = κ ↔ σ.comp τ = κ := fun g σ => by
    constructor
    · intro h1
      ext c
      have h2 : (act g).symm (σ (τ c)) = κ c := DFunLike.congr_fun h1 c
      rw [AlgHom.comp_apply, ← (act g).apply_symm_apply (σ (τ c)), h2, hfix]
    · intro h1
      ext c
      have h2 : σ (τ c) = κ c := DFunLike.congr_fun h1 c
      rw [AlgHom.comp_apply, tw_apply, h2, AlgEquiv.symm_apply_eq, hfix]
  have htr : ∀ σ σ' (b : ℤ), σ.comp τ = κ → σ'.comp τ = κ → f σ ∈ PD.Fil b → f σ' ∈ PD.Fil b := by
    intro σ σ' b h1 h2 hb
    obtain ⟨g, hg⟩ := htrans σ σ' h1 h2
    have h3 : tw act g σ' = σ := by
      ext x
      rw [tw_apply, ← hg, AlgEquiv.symm_apply_apply]
    have h4 := hI g σ'
    rw [h3] at h4
    rw [← h4]
    simpa using PD.Fil_mul 0 b _ _ (hOm _) (PD.Fil_G g b _ hb)
  have hJ : ∀ σ, f σ ∈ PD.Fil J := (mem_filV_coord PD hOm J z).1 hz1
  have hJ1 : ∀ σ, σ.comp τ = κ → f σ ∉ PD.Fil (J + 1) := fun σ hσ hm =>
    hz2 ((mem_filV_coord PD hOm (J + 1) z).2 fun σ' => by
      by_cases hσ' : σ'.comp τ = κ
      · exact htr σ σ' _ hσ hσ' hm
      · change f σ' ∈ _
        rw [hzero σ' hσ']
        exact Submodule.zero_mem _)
  have hinv : ∀ σ, σ.comp τ = κ → ∃ y ∈ PD.Fil (-J), f σ * y = 1 := fun σ hσ => hval J _ (hJ σ) (hJ1 σ hσ)
  choose! yv hyv hyv1 using hinv
  obtain ⟨σ₀, hσ₀⟩ : ∃ σ : LL →ₐ[Qp] Om, σ.comp τ = κ := by
    by_contra hno
    push_neg at hno
    exact hz2 ((mem_filV_coord PD hOm (J + 1) z).2 fun σ' => by
      change f σ' ∈ _
      rw [hzero σ' (hno σ')]
      exact Submodule.zero_mem _)
  set fi : (LL →ₐ[Qp] Om) → BdR := fun σ => if σ.comp τ = κ then yv σ else 0 with hfi
  have hfi1 : ∀ σ, σ.comp τ = κ → f σ * fi σ = 1 := fun σ hσ => by
    simp only [hfi, if_pos hσ]; exact hyv1 σ hσ
  have hfi0 : ∀ σ, ¬ σ.comp τ = κ → fi σ = 0 := fun σ hσ => by simp only [hfi, if_neg hσ]
  have hfiF : ∀ σ, fi σ ∈ PD.Fil (-J) := fun σ => by
    by_cases hσ : σ.comp τ = κ
    · simp only [hfi, if_pos hσ]; exact hyv σ hσ
    · rw [hfi0 σ hσ]; exact Submodule.zero_mem _
  have hcoord : ∀ σ, ev σ (coordInv fi : (Fin 1 → LL) ⊗[Qp] BdR) = fi σ := ev_coordInv fi
  have hII : IsInv PD act χ' fi := fun g σ => by
    by_cases hσ : σ.comp τ = κ
    · have hσ' := (htw g σ).2 hσ
      have e1 : algebraMap Om BdR (σ (χ g : LL)) * algebraMap Om BdR (σ (χ' g : LL)) = 1 := by
        rw [← map_mul, ← map_mul, hχ, map_one, map_one]
      have e2 : PD.actdR g (f (tw act g σ)) * PD.actdR g (fi (tw act g σ)) = 1 := by
        rw [← map_mul, hfi1 _ hσ', map_one]
      have e3 := hI g σ
      have e4 := hfi1 σ hσ
      generalize algebraMap Om BdR (σ (χ g : LL)) = u at *
      generalize algebraMap Om BdR (σ (χ' g : LL)) = u' at *
      generalize PD.actdR g (f (tw act g σ)) = gf at *
      generalize PD.actdR g (fi (tw act g σ)) = gi at *
      generalize f σ = F at *
      generalize fi σ = x at *
      linear_combination (-(u' * gi)) * e4 - x * u' * gi * e3 + x * gf * gi * e1 + x * e2
    · have hσ' : ¬ (tw act g σ).comp τ = κ := fun h' => hσ ((htw g σ).1 h')
      rw [hfi0 σ hσ, hfi0 _ hσ', map_zero, mul_zero]
  have hIE : IsE (τ := τ) (Om := Om) (BdR := BdR) fi := fun c σ => by
    by_cases hσ : σ.comp τ = κ
    · have : σ (τ c) = κ c := DFunLike.congr_fun hσ c
      rw [this, hK]
    · rw [hfi0 σ hσ, mul_zero, mul_zero]
  have hyE : (coordInv fi : (Fin 1 → LL) ⊗[Qp] BdR) ∈ DdRE PD ρ' τ := by
    refine (mem_DdRE_coord PD act hact hρ' τ _).2 ?_
    simp only [hcoord]
    exact ⟨hII, hIE⟩
  refine multV_of_gen PD ρ' τ (-J) (coordInv fi) hyE (fun w hw => ?_) ?_ ?_ a
  · obtain ⟨hIw, hEw⟩ := (mem_DdRE_coord PD act hact hρ' τ w).1 hw
    set hh : (LL →ₐ[Qp] Om) → BdR := fun σ => ev σ w with hhh
    set q : (LL →ₐ[Qp] Om) → BdR := fun σ => hh σ * f σ * f σ with hq
    have hqI : IsInv PD act χ q := fun g σ => by
      have e1 : algebraMap Om BdR (σ (χ g : LL)) * algebraMap Om BdR (σ (χ' g : LL)) = 1 := by
        rw [← map_mul, ← map_mul, hχ, map_one, map_one]
      have e2 := hIw g σ
      have e3 := hI g σ
      simp only [hq, map_mul]
      change _ = hh σ * f σ * f σ
      rw [← e2, ← e3]
      generalize algebraMap Om BdR (σ (χ g : LL)) = u at *
      generalize algebraMap Om BdR (σ (χ' g : LL)) = u' at *
      generalize PD.actdR g (f (tw act g σ)) = gf at *
      generalize PD.actdR g (hh (tw act g σ)) = gh at *
      linear_combination (-(u * gh * gf * gf)) * e1
    have hqE : IsE (τ := τ) (Om := Om) (BdR := BdR) q := fun c σ => by
      have e := hEw c σ
      simp only [hq]
      change _ * hh σ = _ * hh σ at e
      linear_combination (f σ * f σ) * e
    have hqD : (coordInv q : (Fin 1 → LL) ⊗[Qp] BdR) ∈ DdRE PD ρ τ := by
      refine (mem_DdRE_coord PD act hact hρ τ _).2 ?_
      simp only [ev_coordInv]
      exact ⟨hqI, hqE⟩
    obtain ⟨c, hc⟩ := hgen _ hqD
    refine ⟨c, ev_injective (Om := Om) fun σ => ?_⟩
    rw [ev_smul, hcoord]
    have e : hh σ * f σ * f σ = algebraMap Om BdR (σ c) * f σ := by
      have := congrArg (ev σ) hc
      rwa [ev_coordInv, ev_smul] at this
    change hh σ = _
    by_cases hσ : σ.comp τ = κ
    · have d := hfi1 σ hσ
      generalize algebraMap Om BdR (σ c) = C at *
      generalize f σ = F at *
      generalize fi σ = x at *
      generalize hh σ = y at *
      linear_combination (-(y * (F * x + 1))) * d + x * x * e + C * x * d
    · rw [hfi0 σ hσ, mul_zero]
      by_contra h0
      exact hσ (block_of_ne hK hEw h0)
  · exact (mem_filV_coord PD hOm _ _).2 fun σ => by rw [hcoord]; exact hfiF σ
  · intro hm
    have h1 := (mem_filV_coord PD hOm _ _).1 hm σ₀
    rw [hcoord] at h1
    have h2 := PD.Fil_mul _ _ _ _ (hJ σ₀) h1
    rw [hfi1 σ₀ hσ₀, show J + (-J + 1) = 1 by ring] at h2
    exact one_notMem_fil_one PD h2
end GlobalTheory.CompanionTheory.DeRhamChar
