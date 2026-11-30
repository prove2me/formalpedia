-- Prove2me | solution 1 for GlobalTheory.RealPar.HwLine.isKTypeOf_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:25:23.120545+00:00
-- url     : https://prove2.me/submissions/a39a0fe9-773e-4c3b-9b06-97a32d721e05

import Mathlib
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_be.hex_b6.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsOfIsDSPar_d132f62b44ede5bc
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_db.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RhoCompactTwiceEqOfSignBlockOrdered
import Definitions.hex_46.hex_40.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HighestWeightGeneratedWeightsBelow
import Definitions.hex_c1.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HighestWeightLineOfKTypeMultiplicityOne
import Theorems.hex_42.hex_cd.Thm_GlobalTheory_RealPar_HwLine_eq_smul_of_mem_span
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_e9.hex_45.Thm_GlobalTheory_RealPar_BlockOrd_posC_iff
import Theorems.hex_76.hex_72.Thm_GlobalTheory_RealPar_BlockOrd_sameBlock_iff
import Theorems.hex_8d.hex_47.Thm_GlobalTheory_RealPar_HwGen_drop_cons
import Theorems.hex_28.hex_02.Thm_GlobalTheory_RealPar_HwGen_isKC_Eab
import Theorems.hex_b7.hex_14.Thm_GlobalTheory_RealPar_HwGen_mono_stable
import Theorems.hex_77.hex_10.Thm_GlobalTheory_RealPar_HwGen_mono_weight
import Theorems.hex_9a.hex_78.Thm_GlobalTheory_RealPar_HwGen_posC_of_cnt
import Theorems.hex_bf.hex_cb.Thm_GlobalTheory_RealPar_HwGen_weight_of_mem_span
import Theorems.hex_bb.hex_8a.Thm_GlobalTheory_RealPar_TorusWt_isWtOn_iff
import Theorems.hex_f1.hex_58.Thm_GlobalTheory_RealPar_comap_kstable
import Theorems.hex_1a.hex_54.Thm_GlobalTheory_RealPar_isKC_Eab
import Theorems.hex_29.hex_5d.Thm_GlobalTheory_RealPar_isKStableOn_of_kStable
import Theorems.hex_6c.hex_f3.Thm_GlobalTheory_RealPar_kstable_orthogonal
import Theorems.hex_0d.hex_1b.Thm_GlobalTheory_RealPar_mem_hwSub
import Theorems.hex_68.hex_75.Thm_GlobalTheory_RealPar_root_apply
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
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible Formalism.L2.Theta Matrix GlobalTheory.RealPar GlobalTheory.CoverDS
open GlobalTheory.IndefiniteRowSideFullHecke.IsotypicSignedParameters (SignedPar IsDSPar)
open Formalism.MainNotions.S (IsURepOn IsIrredOn IsKFin IsKStableOn IsWtOn IsKTypeOf IsDS IsSqIntOn UJset)
open GlobalTheory GlobalTheory.RealPar GlobalTheory.RealPar.HwLine
open GlobalTheory.RealPar.HwGen (PosRoot mono drop drop_cons mono_weight mono_stable weight_of_mem_span cnt)
variable {p q n : ℕ}
variable {e : Ix p q ≃ Fin n} {ε : Fin n → Bool} {T : GrpData p q} (R : DSRep T)
  {σ : Matrix (Fin n) (Fin n) ℂ → (R.U.H →L[ℂ] R.U.H)}
namespace GlobalTheory.RealPar.HwLine
theorem _root_.solution (h : BlockOrd e ε) (hσ : Factors R.U e σ) (μ : Ix p q → ℚ) {v : R.HK.V}
    (hv : Formalism.BasicNotions.TH.IsHW R.HK.act μ v) :
    IsKTypeOf ε σ (fun i => (μ (e.symm i) : ℝ)) ((Submodule.span ℂ (Set.range (mono R.HK.act v))).map R.ι) := by
  classical
  set W := Submodule.span ℂ (Set.range (mono R.HK.act v)) with hWdef
  have hlie : IsLieAct R.HK.act := R.HK.lie
  have hv0 : v ≠ 0 := hv.1
  obtain ⟨hvw, hvr⟩ := (mem_hwSub R.HK.act μ v).1 hv.2
  have hvW : v ∈ W := Submodule.subset_span ⟨[], rfl⟩
  have hWst : KStable R.HK.act W := mono_stable hlie hvw hvr
  have hWle : ∀ W' : Submodule ℂ R.HK.V, v ∈ W' → KStable R.HK.act W' → W ≤ W' := by
    intro W' hvW' hW'
    rw [hWdef, Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    induction l with
    | nil => exact hvW'
    | cons r l ih => exact hW' _ (HwGen.isKC_Eab r.2) _ ih
  obtain ⟨W0, hW0f, hvW0, hW0s⟩ := R.HK.kfin v
  have := hW0f
  have hWf : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le (hWle W0 hvW0 hW0s)
  have hι : Function.Injective R.ι := R.ι_inj
  have hKs : IsKStableOn ε σ (W.map R.ι) := isKStableOn_of_kStable p q n e ε T R σ h hσ W hWf hWst
  refine ⟨inferInstance, hKs, ?_, ?_, ?_⟩
  · intro S' hS'le hS'
    have hS'f : FiniteDimensional ℂ S' := Submodule.finiteDimensional_of_le hS'le
    have : CompleteSpace S' := FiniteDimensional.complete ℂ S'
    have hCK : IsKStableOn ε σ (S'ᗮ ⊓ W.map R.ι) := fun g hg x hx =>
      Submodule.mem_inf.2 ⟨kstable_orthogonal R h hσ hS' g hg x (Submodule.mem_inf.1 hx).1,
        hKs g hg x (Submodule.mem_inf.1 hx).2⟩
    have hCf : FiniteDimensional ℂ ↥(S'ᗮ ⊓ W.map R.ι) := Submodule.finiteDimensional_of_le inf_le_right
    obtain ⟨-, hS0map, hS0st⟩ := comap_kstable R h hσ hS'f hS'
    obtain ⟨-, -, hC0st⟩ := comap_kstable R h hσ hCf hCK
    have hdisj : ∀ x, x ∈ S'.comap R.ι → x ∈ (S'ᗮ ⊓ W.map R.ι).comap R.ι → x = 0 := by
      intro x hx1 hx2
      apply hι
      rw [map_zero]
      have hbot := Submodule.inf_orthogonal_eq_bot S'
      rw [Submodule.eq_bot_iff] at hbot
      exact hbot _ (Submodule.mem_inf.2 ⟨hx1, (Submodule.mem_inf.1 hx2).1⟩)
    have hsup : S' ⊔ S'ᗮ ⊓ W.map R.ι = W.map R.ι :=
      Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hS'le
    have hιv : R.ι v ∈ S' ⊔ S'ᗮ ⊓ W.map R.ι := hsup.symm ▸ Submodule.mem_map_of_mem hvW
    obtain ⟨s', hs', c', hc', hsc⟩ := Submodule.mem_sup.1 hιv
    obtain ⟨s, hsW, rfl⟩ := Submodule.mem_map.1 (hS'le hs')
    obtain ⟨t, -, rfl⟩ := Submodule.mem_map.1 (Submodule.mem_inf.1 hc').2
    have hs : s ∈ S'.comap R.ι := Submodule.mem_comap.2 hs'
    have ht : t ∈ (S'ᗮ ⊓ W.map R.ι).comap R.ι := Submodule.mem_comap.2 hc'
    have hvst : v = s + t := hι (by rw [map_add]; exact hsc.symm)
    have hsw : ∀ a, R.HK.act (Eab a a) s = ((μ a : ℚ) : ℂ) • s := by
      intro a
      have hK : IsKC (Eab a a) := isKC_Eab ((h.sameBlock_iff a a).2 rfl)
      have e1 := hvw a
      rw [hvst, map_add, smul_add] at e1
      have hm1 : R.HK.act (Eab a a) s - ((μ a : ℚ) : ℂ) • s ∈ S'.comap R.ι :=
        Submodule.sub_mem _ (hS0st _ hK _ hs) (Submodule.smul_mem _ _ hs)
      have hm2 : R.HK.act (Eab a a) s - ((μ a : ℚ) : ℂ) • s ∈ (S'ᗮ ⊓ W.map R.ι).comap R.ι := by
        have he : R.HK.act (Eab a a) s - ((μ a : ℚ) : ℂ) • s =
            ((μ a : ℚ) : ℂ) • t - R.HK.act (Eab a a) t := by
          rw [sub_eq_sub_iff_add_eq_add, e1]; abel
        rw [he]
        exact Submodule.sub_mem _ (Submodule.smul_mem _ _ ht) (hC0st _ hK _ ht)
      exact sub_eq_zero.1 (hdisj _ hm1 hm2)
    obtain ⟨c, hc⟩ := eq_smul_of_mem_span hlie hvw hsW hsw
    by_cases hc0 : c = 0
    · left
      have htv : t = v := by rw [hvst, ← hc, hc0, zero_smul, zero_add]
      have hWC : W ≤ (S'ᗮ ⊓ W.map R.ι).comap R.ι := hWle _ (htv ▸ ht) hC0st
      have hS0bot : S'.comap R.ι = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro x hx
        obtain ⟨y, hyW, hyx⟩ := Submodule.mem_map.1 (hS'le (Submodule.mem_comap.1 hx))
        obtain rfl : y = x := hι hyx
        exact hdisj y hx (hWC hyW)
      rw [← hS0map, hS0bot, Submodule.map_bot]
    · right
      have hvS0 : v ∈ S'.comap R.ι := by
        have hv' : v = c⁻¹ • s := by rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
        rw [hv']
        exact Submodule.smul_mem _ _ hs
      have hWS : W ≤ S'.comap R.ι := hWle _ hvS0 hS0st
      refine le_antisymm hS'le ?_
      calc W.map R.ι ≤ (S'.comap R.ι).map R.ι := Submodule.map_mono hWS
        _ = S' := hS0map
  · refine ⟨R.ι v, Submodule.mem_map_of_mem hvW, fun h0 => hv0 (hι (by rw [h0, map_zero])), ?_⟩
    refine (TorusWt.isWtOn_iff p q n e ε T R σ h hσ _ v).2 fun a => ?_
    simp only [hvw a, Equiv.symm_apply_apply, Complex.ofReal_ratCast]
  · intro ν x hx hx0 hxw
    obtain ⟨w, hwW, rfl⟩ := Submodule.mem_map.1 hx
    have hw0 : w ≠ 0 := fun h0 => hx0 (by rw [h0, map_zero])
    have hww := (TorusWt.isWtOn_iff p q n e ε T R σ h hσ ν w).1 hxw
    obtain ⟨l, hl⟩ := weight_of_mem_span (fun a => R.HK.act (Eab a a)) (mono R.HK.act v)
      (fun l a => ((((μ a : ℚ) : ℝ) - drop l a : ℝ) : ℂ)) (fun l a => mono_weight hlie hvw l a)
      (fun a => ((ν (e a) : ℝ) : ℂ)) w hwW hw0 hww
    have hl' : ∀ a, ((μ a : ℚ) : ℝ) - drop l a = ν (e a) :=
      fun a => Complex.ofReal_injective (congrFun hl a)
    have key : ∀ x, ∑ i, ∑ j, (cnt l (e.symm i) (e.symm j) : ℝ) * Formalism.REAL.root i j (e x) = drop l x := by
      intro x
      rw [← Equiv.sum_comp e]
      refine (Finset.sum_congr rfl fun a _ => (Equiv.sum_comp e _).symm).trans ?_
      simp only [Equiv.symm_apply_apply, root_apply e, drop]
    refine ⟨fun i j => cnt l (e.symm i) (e.symm j), fun i j hij => ?_, ?_⟩
    · have := (h.posC_iff _ _).1 (HwGen.posC_of_cnt l _ _ hij)
      simpa using this
    · funext k
      obtain ⟨x, rfl⟩ := e.surjective k
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Equiv.symm_apply_apply]
      linarith [key x, hl' x]
end GlobalTheory.RealPar.HwLine
