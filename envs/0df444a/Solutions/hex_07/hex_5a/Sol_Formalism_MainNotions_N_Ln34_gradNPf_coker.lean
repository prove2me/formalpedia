-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.gradNPf_coker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:09:12.190279+00:00
-- url     : https://prove2.me/submissions/df6299fd-5a73-4c5e-a81d-5f0d068bae7b

import Definitions.hex_4e.hex_75.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantUniformizer
import Definitions.hex_82.hex_3e.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GradNPfA
import Theorems.hex_b3.hex_cc.Thm_P2M_Formalism_MainNotions_N_Ln34_gradNPf__D_smul_fd9c134e926d
import Theorems.hex_05.hex_01.Thm_Formalism_MainNotions_N_Ln34_gradNPf_tf
import Theorems.hex_b8.hex_14.Thm_P2M_Formalism_MainNotions_N_Ln34_gradNPf_DelS___881cb6662a0c
import Theorems.hex_71.hex_20.Thm_P2M_Formalism_MainNotions_N_Ln34_gradNPf_letS___93df763808f8
import Theorems.hex_c6.hex_ae.Thm_Formalism_MainNotions_N_Ln34_gradNPf_PiNS_DelS
import Theorems.hex_02.hex_bb.Thm_Formalism_MainNotions_N_Ln34_gradNPf_PiNS_anti
import Theorems.hex_e4.hex_20.Thm_Formalism_MainNotions_N_Ln34_exists_gam_pow_smul_sub_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_e1.hex_42.Thm_Formalism_MainNotions_N_Ln34_mem_DelS
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ad.hex_67.Thm_Formalism_ResultantValuation_LaplaceProof_glue_castAdd
import Theorems.hex_0d.hex_a9.Thm_Formalism_ResultantValuation_LaplaceProof_glue_natAdd
import Theorems.hex_db.hex_4d.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_castAdd
import Theorems.hex_ca.hex_0f.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_natAdd
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_natAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_natAdd
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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


section
noncomputable section
namespace Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
section Local
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)
private theorem mem_DelS_iff_forall_gammaD_fixed {x : W.DD T} : x ∈ DelS W T ↔ ∀ δ ∈ W.DelF, W.γD T δ x = x := by
  first
  | exact mem_DelS W T x
  | simp only [DelS, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
      sub_eq_zero]
end Local
end Formalism.MainNotions.N.Ln34
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)
namespace Formalism.MainNotions.N.Ln34
theorem _root_.solution (π' f t : LetA O n) (c₀ : O) (hf : W.γA W.gam π' = π' * f)
    (ht : f - algebraMap O (LetA O n) c₀ = π' * t)
    (hu : IsUnit (algebraMap (LetA O n) W.EE π'))
    (hπΔ : ∀ δ ∈ W.DelF, W.γA δ π' = π')
    (hγN : ∀ x ∈ W.NΔ T, ∃ d ∈ W.N T, W.γD T W.gam x - x = π' • d)
    (c : ZMod n) (z : W.DD T) (hz : z ∈ PiNS W T π' 1 ⊓ letS W T c) (k : ℕ) (hk : 1 ≤ k) :
    ∃ x ∈ PiNS W T π' 1 ⊓ letS W T c,
      (∏ y ∈ Finset.Ico 1 k, (c₀ ^ y - 1)) • z - (W.γD T W.gam x - x) ∈
        PiNS W T π' k ⊓ letS W T c := by
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨0, Submodule.zero_mem _, ?_⟩
    simp only [Finset.Ico_self, Finset.prod_empty, one_smul, map_zero, sub_zero]
    exact hz
  | succ k hk ih =>
    obtain ⟨xk, hxk, hr⟩ := ih
    set R := (∏ y ∈ Finset.Ico 1 k, (c₀ ^ y - 1)) • z - (W.γD T W.gam xk - xk) with hR
    have hrP := (Submodule.mem_inf.mp hr).1
    have hrL := (Submodule.mem_inf.mp hr).2
    have hrP' := hrP
    simp only [PiNS, Formalism.MainNotions.DeltaInvariantLattices.aN, Submodule.mem_inf, Submodule.restrictScalars_mem,
      Submodule.mem_map] at hrP'
    obtain ⟨⟨r', hr'N, hr'eq⟩, hrΔ⟩ := hrP'
    have hr'eq' : π' ^ k • r' = R := hr'eq
    have hΔr := (mem_DelS_iff_forall_gammaD_fixed W T).mp hrΔ
    have hr'Δ : r' ∈ W.NΔ T := by
      show r' ∈ W.N T ∧ ∀ δ ∈ W.DelF, W.γD T δ r' = r'
      refine ⟨hr'N, fun δ hδ => ?_⟩
      have h2 : W.γA δ (π' ^ k) = π' ^ k := by rw [map_pow, hπΔ δ hδ]
      have h1 : π' ^ k • (W.γD T δ r' - r') = 0 := by
        rw [smul_sub, ← h2, ← gradNPf_γD_smul, h2, hr'eq', hΔr δ hδ, sub_self]
      have hu' : IsUnit (algebraMap (LetA O n) W.EE (π' ^ k)) := by
        rw [map_pow]; exact hu.pow k
      exact sub_eq_zero.mp (gradNPf_tf W T (π' ^ k) hu' _ h1)
    obtain ⟨w, hwN, hw⟩ := exists_gam_pow_smul_sub_eq W T π' f t c₀ hf ht hγN k r' hr'Δ
    rw [hr'eq'] at hw
    have hxkP := (Submodule.mem_inf.mp hxk).1
    have hxkL := (Submodule.mem_inf.mp hxk).2
    have hzP := (Submodule.mem_inf.mp hz).1
    have hzL := (Submodule.mem_inf.mp hz).2
    have hRP1 : R ∈ PiNS W T π' 1 := gradNPf_PiNS_anti W T π' hk hrP
    have hxP : (c₀ ^ k - 1) • xk + R ∈ PiNS W T π' 1 :=
      Submodule.add_mem _ (Submodule.smul_mem _ _ hxkP) hRP1
    have hxL : (c₀ ^ k - 1) • xk + R ∈ letS W T c :=
      Submodule.add_mem _ (Submodule.smul_mem _ _ hxkL) hrL
    refine ⟨(c₀ ^ k - 1) • xk + R, Submodule.mem_inf.mpr ⟨hxP, hxL⟩, ?_⟩
    have hPz : (∏ y ∈ Finset.Ico 1 k, (c₀ ^ y - 1)) • z = R + (W.γD T W.gam xk - xk) := by
      rw [hR]; abel
    have hE : (∏ y ∈ Finset.Ico 1 (k + 1), (c₀ ^ y - 1)) • z -
        (W.γD T W.gam ((c₀ ^ k - 1) • xk + R) - ((c₀ ^ k - 1) • xk + R)) = π' ^ (k + 1) • (-w) := by
      rw [Finset.prod_Ico_succ_top hk, mul_comm, mul_smul, hPz, map_add, map_smul, smul_neg, ← hw]
      simp only [smul_add, smul_sub]
      abel
    have hγxP : W.γD T W.gam ((c₀ ^ k - 1) • xk + R) ∈ DelS W T :=
      gradNPf_DelS_γ W T W.gam (gradNPf_PiNS_DelS W T π' 1 hxP)
    have hγxL := gradNPf_letS_γ W T W.gam c hxL
    have hzΔ := gradNPf_PiNS_DelS W T π' 1 hzP
    have hxΔ := gradNPf_PiNS_DelS W T π' 1 hxP
    rw [PiNS]
    refine Submodule.mem_inf.mpr ⟨Submodule.mem_inf.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [hE]
      exact (Submodule.restrictScalars_mem _ _ _).mpr
        (Submodule.mem_map.mpr ⟨-w, Submodule.neg_mem _ hwN, rfl⟩)
    · exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hzΔ) (Submodule.sub_mem _ hγxP hxΔ)
    · exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hzL) (Submodule.sub_mem _ hγxL hxL)
end Formalism.MainNotions.N.Ln34
