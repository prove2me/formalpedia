-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.RankBounds.Fl_gr_rank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:49:16.306427+00:00
-- url     : https://prove2.me/submissions/6bc4b380-243d-4ccc-b47a-cce4db331d33

import Definitions.hex_f3.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionRingAll
import Definitions.hex_eb.hex_97.Def_Formalism_SharpRestriction_LevelLetterCocycles_ModelKStep
import Definitions.hex_c5.hex_d7.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_RankInverseBounds
import Definitions.hex_ea.hex_34.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_RankLinkProof
import Definitions.hex_92.hex_80.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GradNPfB
import Definitions.hex_37.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FrobPiNPf
import Definitions.hex_41.hex_b3.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_RankBounds
import Theorems.hex_b7.hex_8e.Thm_Formalism_MainNotions_N_Ln34_RankBounds_smulE_tmul
import Theorems.hex_93.hex_81.Thm_Formalism_MainNotions_N_Ln34_RankBounds_smulLA_eq
import Theorems.hex_4f.hex_0b.Thm_Formalism_MainNotions_N_Ln34_RankBounds_smulE_smulE
import Theorems.hex_f2.hex_50.Thm_Formalism_MainNotions_N_Ln34_RankBounds_smulE_one
import Theorems.hex_c2.hex_bb.Thm_Formalism_MainNotions_N_Ln34_RankBounds_toLA_tmul
import Theorems.hex_2b.hex_88.Thm_Formalism_MainNotions_N_Ln34_RankBounds_smulLA_mul
import Theorems.hex_a7.hex_c9.Thm_Formalism_CL_CSharpG_key
import Theorems.hex_8e.hex_24.Thm_Formalism_CL_key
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
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4d.hex_72.Thm_Formalism_ResultantValuation_AdjugateJacobi_key
import Theorems.hex_ad.hex_67.Thm_Formalism_ResultantValuation_LaplaceProof_glue_castAdd
import Theorems.hex_0d.hex_a9.Thm_Formalism_ResultantValuation_LaplaceProof_glue_natAdd
import Theorems.hex_db.hex_4d.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_castAdd
import Theorems.hex_ca.hex_0f.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_natAdd
import Theorems.hex_02.hex_af.Thm_Formalism_ResultantValuation_ParabolicCounting_smul_def
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_f3.hex_de.Thm_Formalism_ZetaNonvanishing_EisensteinCokernelLengthsFacts_FactorialValuationBoundsFacts_key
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.RankBounds
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules TensorProduct
open scoped Classical
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (π' : LetA O n) (c : ZMod n)
variable {W T π' c}
variable (S : Submodule O (LcQ W T π' c))
namespace Formalism.MainNotions.N.Ln34.RankBounds
theorem _root_.solution (Eπ : LetA O n) (h' : ℕ) (f : ℕ → LetA O n)
    (hEu : IsUnit (algebraMap (LetA O n) W.EE Eπ)) (k : ℕ)
    (hdiv : ∀ a ∈ W.AΔ, ∃ (a₀ : O) (b : LetA O n), b ∈ W.AΔ ∧
      (letE c : LetA O n) * a = (letE c : LetA O n) * (algebraMap O (LetA O n) a₀ + f k * b)) :
    Module.rank O (Formalism.MainNotions.N.Ln34.RankInverseBounds.Gr (Fl S Eπ h' f k) (Fl S Eπ h' f (k + 1))) ≤
      Module.rank O S := by
  have hu : IsUnit (algebraMap (LetA O n) W.EE (Eπ ^ h')) := by rw [map_pow]; exact hEu.pow h'
  set Λi : W.EE := ↑(hu.unit⁻¹) with hΛi
  have hΛ : algebraMap (LetA O n) W.EE (Eπ ^ h') * Λi = 1 := by
    rw [hΛi]; exact hu.mul_val_inv
  set Pk := ∏ j ∈ Finset.range k, f j with hPk
  let e0 : ↥S →ₗ[O] LA W T π' c :=
    smulE W T π' c Λi ∘ₗ smulLA W T π' c Pk ∘ₗ toLA W T π' c S ∘ₗ TensorProduct.mk O ↥W.AΔ ↥S 1
  have he0s : ∀ s : ↥S, smulLA W T π' c (Eπ ^ h') (e0 s) =
      smulLA W T π' c Pk (toLA W T π' c S (1 ⊗ₜ s)) := by
    intro s
    simp only [e0, LinearMap.coe_comp, Function.comp_apply, TensorProduct.mk_apply]
    rw [smulLA_eq (Eπ ^ h'), smulE_smulE, hΛ, smulE_one]
  have he0 : ∀ s : ↥S, e0 s ∈ Fl S Eπ h' f k := fun s =>
    ⟨toLA W T π' c S (1 ⊗ₜ s), ⟨_, rfl⟩, (he0s s).symm⟩
  let θ := ((Fl S Eπ h' f (k + 1)).comap (Fl S Eπ h' f k).subtype).mkQ ∘ₗ
    LinearMap.codRestrict (Fl S Eπ h' f k) e0 he0
  have key : ∀ r ∈ LinearMap.range (toLA W T π' c S), ∃ s : ↥S,
      r - toLA W T π' c S (1 ⊗ₜ s) ∈ (LinearMap.range (toLA W T π' c S)).map (smulLA W T π' c (f k)) := by
    rintro _ ⟨t, rfl⟩
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul a s =>
      obtain ⟨a₀, b, hb, hab⟩ := hdiv a a.2
      refine ⟨a₀ • s, toLA W T π' c S (⟨b, hb⟩ ⊗ₜ s), ⟨_, rfl⟩, ?_⟩
      rw [toLA_tmul, toLA_tmul, toLA_tmul, smulLA_eq, smulE_tmul, Submodule.coe_smul,
        TensorProduct.tmul_smul, TensorProduct.smul_tmul', ← TensorProduct.sub_tmul]
      congr 1
      have h2 := congrArg (algebraMap (LetA O n) W.EE) hab
      simp only [map_mul, map_add, Subalgebra.coe_one, mul_one] at h2 ⊢
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply O (LetA O n) W.EE]
      linear_combination -h2
    | add x y hx hy =>
      obtain ⟨s₁, hs₁⟩ := hx
      obtain ⟨s₂, hs₂⟩ := hy
      refine ⟨s₁ + s₂, ?_⟩
      have := add_mem hs₁ hs₂
      convert this using 1
      simp only [map_add, TensorProduct.tmul_add]
      abel
  have hsurj : Function.Surjective θ := by
    intro q
    induction q using Submodule.Quotient.induction_on with | H x => ?_
    obtain ⟨r, hr, hrx⟩ := x.2
    obtain ⟨s, r', hr', hs⟩ := key r hr
    refine ⟨s, ?_⟩
    simp only [θ, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply]
    rw [Submodule.Quotient.eq]
    show ((LinearMap.codRestrict (Fl S Eπ h' f k) e0 he0 s : LA W T π' c) - (x : LA W T π' c)) ∈
      Fl S Eπ h' f (k + 1)
    refine ⟨-r', (LinearMap.range (toLA W T π' c S)).neg_mem hr', ?_⟩
    simp only [LinearMap.codRestrict_apply, map_sub, he0s, ← hrx]
    rw [Finset.prod_range_succ, smulLA_mul, ← hPk, map_neg, hs, ← map_sub]
    congr 1
    abel
  exact LinearMap.rank_le_of_surjective θ hsurj
end Formalism.MainNotions.N.Ln34.RankBounds
