-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.Additive.exists_approx_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:20:02.391134+00:00
-- url     : https://prove2.me/submissions/495ad683-4bf2-472b-b987-75a353345a3e

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_0d.hex_81.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDense
import Definitions.hex_76.hex_fb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsSupported
import Definitions.hex_e2.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeakApproximationIntegral
import Theorems.hex_ac.hex_b3.Thm_GlobalTheory_CompanionTheory_PlaneSA_Additive_exists_small
import Theorems.hex_d5.hex_24.Thm_GlobalTheory_CompanionTheory_PlaneSA_Additive_norm_algebraMap_inf
import Theorems.hex_62.hex_9f.Thm_GlobalTheory_CompanionTheory_PlaneSA_Additive_exists_radius
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_CompanionTheory_PlaneSA_Additive_exists_norm_bound
import Theorems.hex_4d.hex_4e.Thm_GlobalTheory_CompanionTheory_PlaneSA_Additive_exists_scale
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_36.hex_28.Thm_GlobalTheory_Published_StrongApprox_evalV_single_ne
import Theorems.hex_fe.hex_7d.Thm_GlobalTheory_Published_StrongApprox_evalV_single_same
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_a2.hex_dd.Thm_GroundTheory_Automorphic_coe_diagonalGL
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_f8.hex_84.Thm_GroundTheory_Global_adeleRing_mul_fst
import Theorems.hex_18.hex_00.Thm_GroundTheory_Global_adeleRing_mul_snd
import Theorems.hex_eb.hex_89.Thm_GroundTheory_Global_coe_mem_adicCompletionIntegers_iff
import Theorems.hex_35.hex_d9.Thm_GroundTheory_Global_exists_isCompact_forall_exists_sub_mem
import Theorems.hex_e2.hex_48.Thm_GroundTheory_Global_finiteAdeleInr_fst
import Theorems.hex_ad.hex_96.Thm_GroundTheory_Global_finiteAdeleInr_snd
import Theorems.hex_05.hex_c8.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_self
import Theorems.hex_f4.hex_5f.Thm_GroundTheory_Global_infiniteAdeleInl_fst
import Theorems.hex_d3.hex_d5.Thm_GroundTheory_Global_infiniteAdeleInl_snd
import Theorems.hex_73.hex_db.Thm_GroundTheory_Global_infinitePlaceIncl_snd
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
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
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.RestrictedProduct.matrixUnitsEquiv_apply
attribute [local simp] GroundTheory.Automorphic.coe_diagonalGL
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.adeleRing_mul_fst
attribute [local simp] GroundTheory.Global.adeleRing_mul_snd
attribute [local simp] GroundTheory.Global.finiteAdeleInr_fst
attribute [local simp] GroundTheory.Global.finiteAdeleInr_snd
attribute [local simp] GroundTheory.Global.finiteAdeleSingleAdd_apply_self
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_fst
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_snd
attribute [local simp] GroundTheory.Global.infinitePlaceIncl_snd
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology NumberField.mixedEmbedding
open scoped NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.Additive
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.PlaneSA.Additive
theorem _root_.solution (s : Pl F) (T₁ : Finset (InfinitePlace F))
    (T₂ : Finset (HeightOneSpectrum (𝓞 F))) (h₁ : ∀ w ∈ T₁, (Sum.inl w : Pl F) ≠ s)
    (h₂ : ∀ v ∈ T₂, (Sum.inr v : Pl F) ≠ s)
    (cI : ∀ w : InfinitePlace F, w.Completion) (OI : ∀ w : InfinitePlace F, Set w.Completion)
    (hOI : ∀ w ∈ T₁, OI w ∈ 𝓝 (cI w))
    (cF : ∀ v : HeightOneSpectrum (𝓞 F), v.adicCompletion F)
    (OF : ∀ v : HeightOneSpectrum (𝓞 F), Set (v.adicCompletion F))
    (hOF : ∀ v ∈ T₂, IsOpen (OF v) ∧ cF v ∈ OF v) :
    ∃ t : F, (∀ w ∈ T₁, algebraMap F w.Completion t ∈ OI w) ∧
      (∀ v ∈ T₂, algebraMap F (v.adicCompletion F) t ∈ OF v) ∧
      ∀ v : HeightOneSpectrum (𝓞 F), v ∉ T₂ → (Sum.inr v : Pl F) ≠ s →
        algebraMap F (v.adicCompletion F) t ∈ v.adicCompletionIntegers F := by
  classical
  let xF : Af F := ∑ v ∈ T₂, singleV F v (cF v)
  have hev : ∀ v, evalV F v xF = ∑ v' ∈ T₂, evalV F v (singleV F v' (cF v')) := fun v => by
    simp only [xF, map_sum]
  have hxT : ∀ v ∈ T₂, evalV F v xF = cF v := fun v hv => by
    rw [hev, Finset.sum_eq_single v (fun v' _ hne => StrongApprox.evalV_single_ne hne.symm _)
      (fun h => absurd hv h), StrongApprox.evalV_single_same]
  have hxN : ∀ v, v ∉ T₂ → evalV F v xF = 0 := fun v hv => by
    rw [hev]
    exact Finset.sum_eq_zero fun v' hv' =>
      StrongApprox.evalV_single_ne (fun e : v = v' => hv (by rw [e]; exact hv')) _
  let x : AF F := pairA F cI xF

  obtain ⟨r, hr, hball⟩ := exists_radius (F := F) cI
    (fun w => if w ∈ T₁ then OI w else Set.univ) (fun w => by
      by_cases h : w ∈ T₁
      · simpa only [if_pos h] using hOI w h
      · simp only [if_neg h]
        exact Filter.univ_mem)

  obtain ⟨d, hd0, hd⟩ := exists_scale (F := F) T₂
    (fun v => (fun z : v.adicCompletion F => cF v - z) ⁻¹' OF v) (fun v hv => by
      refine ⟨(hOF v hv).1.preimage (continuous_const.sub continuous_id), ?_⟩
      show cF v - 0 ∈ OF v
      rw [sub_zero]
      exact (hOF v hv).2)
  obtain ⟨C, hC, hcov⟩ := GroundTheory.Global.exists_isCompact_forall_exists_sub_mem F
  obtain ⟨R, hR, hbd⟩ := exists_norm_bound hC
  obtain ⟨y, hy0, hyw, hyv⟩ := exists_small s hd0 (div_pos hr hR)
  have hdF : (d : F) ≠ 0 := by simpa using hd0
  set y₀ : F := (d : F) * y with hy₀
  have hy₀0 : y₀ ≠ 0 := mul_ne_zero hdF hy0
  obtain ⟨k, hk⟩ := hcov (algebraMap F (AF F) y₀⁻¹ * x)
  set e : AF F := algebraMap F (AF F) y₀⁻¹ * x - algebraMap F (AF F) k with he
  have hxe : x = algebraMap F (AF F) (y₀ * k) + algebraMap F (AF F) y₀ * e := by
    have h1 : algebraMap F (AF F) y₀ * algebraMap F (AF F) y₀⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hy₀0, map_one]
    rw [he, map_mul]
    linear_combination (-x) * h1
  have hcompI : ∀ w : InfinitePlace F, algebraMap F w.Completion (y₀ * k) =
      cI w - algebraMap F w.Completion y₀ * e.1 w := fun w => by
    have h : cI w = algebraMap F w.Completion (y₀ * k) + algebraMap F w.Completion y₀ * e.1 w :=
      congrArg (fun a : AF F => a.1 w) hxe
    rw [h]; ring
  have hcompF : ∀ v : HeightOneSpectrum (𝓞 F), algebraMap F (v.adicCompletion F) (y₀ * k) =
      evalV F v xF - algebraMap F (v.adicCompletion F) y₀ * e.2 v := fun v => by
    have h : evalV F v xF = algebraMap F (v.adicCompletion F) (y₀ * k) +
        algebraMap F (v.adicCompletion F) y₀ * e.2 v :=
      congrArg (fun a : AF F => evalV F v a.2) hxe
    rw [h]; ring
  have hOv : ∀ v : HeightOneSpectrum (𝓞 F), (Sum.inr v : Pl F) ≠ s →
      ∃ o ∈ v.adicCompletionIntegers F, algebraMap F (v.adicCompletion F) y₀ * e.2 v =
        algebraMap F (v.adicCompletion F) (d : F) * o := fun v hv => by
    have h1 : algebraMap F (v.adicCompletion F) y ∈ v.adicCompletionIntegers F :=
      (GroundTheory.Global.coe_mem_adicCompletionIntegers_iff v y).2 (hyv v hv)
    have h2 : e.2 v ∈ v.adicCompletionIntegers F := hk.2 v
    refine ⟨_, mul_mem h1 h2, ?_⟩
    rw [hy₀, map_mul, mul_assoc]
  refine ⟨y₀ * k, fun w hw => ?_, fun v hv => ?_, fun v hvT hvs => ?_⟩
  · have hlt : ‖algebraMap F w.Completion y₀ * e.1 w‖ < r := by
      rw [norm_mul, norm_algebraMap_inf]
      have h1 : w y₀ < r / R := hyw w (h₁ w hw)
      have h2 : ‖e.1 w‖ ≤ R := hbd _ hk.1 w
      calc w y₀ * ‖e.1 w‖ ≤ w y₀ * R := mul_le_mul_of_nonneg_left h2 (apply_nonneg _ _)
        _ < r / R * R := mul_lt_mul_of_pos_right h1 hR
        _ = r := by field_simp
    have := hball w _ hlt
    simp only [if_pos hw] at this
    rw [hcompI]
    exact this
  · obtain ⟨o, ho, heq⟩ := hOv v (h₂ v hv)
    rw [hcompF, hxT v hv, heq]
    exact (hd v o ho).1 hv
  · obtain ⟨o, ho, heq⟩ := hOv v hvs
    rw [hcompF, hxN v hvT, heq, zero_sub]
    exact neg_mem ((hd v o ho).2 hvT)
end GlobalTheory.CompanionTheory.PlaneSA.Additive
