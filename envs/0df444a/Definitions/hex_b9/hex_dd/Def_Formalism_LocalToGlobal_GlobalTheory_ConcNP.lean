-- Prove2me | Definitions.hex_b9.hex_dd.Def_Formalism_LocalToGlobal_GlobalTheory_ConcNP
-- name    : Formalism_LocalToGlobal_GlobalTheory_ConcNP
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-09T00:12:08.209777+00:00
-- url     : https://prove2.me/theorems/b9ddf238-628c-5cb2-99af-2b5115dba6c3
-- title:
--   Conc NP
-- statement:
--   Definitions and structural lemmas for Conc NP, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/ConcNP.lean

import Definitions.hex_f8.hex_e3.Def_Formalism_LocalToGlobal_GlobalTheory_IrreducibleOfCountSizes
import Definitions.hex_95.hex_1f.Def_Formalism_PadicSubsetSums_StableGradedCounts_DominantNumbersEighthOfSharp
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ad.hex_67.Thm_Formalism_ResultantValuation_LaplaceProof_glue_castAdd
import Theorems.hex_0d.hex_a9.Thm_Formalism_ResultantValuation_LaplaceProof_glue_natAdd
import Theorems.hex_db.hex_4d.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_castAdd
import Theorems.hex_ca.hex_0f.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_natAdd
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_natAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_natAdd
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
open NumberField
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.ConcN
open Formalism Formalism.LFunctionChainParameters Formalism.L2.Col Formalism.L2.GlobalTheoryTheory.FamCol
example {K : Type} [Field K] [NumberField K] [StarRing K] {I : Type} [Fintype I]
    {C : ColObj K I} {R : RowArg C} {x ε : ℝ} :
    IrrAt R x ε = ((1 - LChain6.E7 x ε) * (Fintype.card (R.κ ⊕ R.κ₁) : ℝ) ≤ (Fintype.card R.κ : ℝ)) := rfl
example {K : Type} [Field K] [NumberField K] [StarRing K] {I : Type} [Fintype I]
    {C : ColObj K I} {R : RowArg C} {x ε : ℝ} (h : FamColC.RowTr C R x ε) : IrrAt R x ε := FamColC.RowTr.irr h
example {K : Type} [Field K] [NumberField K] [StarRing K] {I : Type} {C : ColObj K I} (R : RowArg C)
    (hpos : 0 < Fintype.card (R.κ ⊕ R.κ₁)) :
    CountAt R 0 ((Fintype.card R.κ₁ : ℝ) / (Fintype.card (R.κ ⊕ R.κ₁) : ℝ)) 0 := by
  have hp : (0 : ℝ) < (Fintype.card (R.κ ⊕ R.κ₁) : ℝ) := by exact_mod_cast hpos
  refine ⟨(Fintype.card R.κ₁ : ℝ) / (Fintype.card (R.κ ⊕ R.κ₁) : ℝ), 0, Fintype.card R.κ₁, 0,
    Fintype.card (R.κ ⊕ R.κ₁), le_refl _, by norm_num, hp, by positivity, le_refl _, le_refl _, le_refl _,
    by simp, ?_, by simp, by simp⟩
  rw [div_mul_cancel₀ _ hp.ne']; simp
example (x ε C : ℝ) (hx : 0 ≤ x) : NumbersAt x ε 0 C 0 0 :=
  ⟨le_refl _, by norm_num, by positivity, by positivity⟩
example {K : Type} [Field K] [NumberField K] [StarRing K] {I : Type} {C : ColObj K I} (R : RowArg C)
    (x ε : ℝ) (hx : 0 < x) (hε : 0 < ε) (h0 : Fintype.card R.κ = 0) (h1 : 1 ≤ Fintype.card R.κ₁) :
    ¬ IrrAt R x ε := by
  unfold IrrAt
  have hE : LChain6.E7 x ε < 1 := by
    show Real.exp (-(x ^ (ε / 7))) < 1
    have := Real.rpow_pos_of_pos hx (ε / 7)
    calc Real.exp (-(x ^ (ε / 7))) < Real.exp 0 := Real.exp_lt_exp.2 (by linarith)
      _ = 1 := Real.exp_zero
  rw [Fintype.card_sum, h0]
  have : (1 : ℝ) ≤ (Fintype.card R.κ₁ : ℝ) := by exact_mod_cast h1
  push_cast
  nlinarith
example {K : Type} [Field K] [NumberField K] [StarRing K] {I : Type} {C : ColObj K I} (R : RowArg C)
    (hpos : 0 < Fintype.card (R.κ ⊕ R.κ₁)) :
    CountBoundForCompatibleRows (k := ℚ) R ((Fin (Fintype.card R.κ₁) → ℚ) × (Fin (Fintype.card R.κ) → ℚ))
      ((LinearMap.inl ℚ _ _).comp (LinearMap.fst ℚ _ _)) 0 0
      ((Fintype.card R.κ₁ : ℝ) / (Fintype.card (R.κ ⊕ R.κ₁) : ℝ)) 0 := by
  set e := (LinearMap.inl ℚ (Fin (Fintype.card R.κ₁) → ℚ) (Fin (Fintype.card R.κ) → ℚ)).comp
    (LinearMap.fst ℚ (Fin (Fintype.card R.κ₁) → ℚ) (Fin (Fintype.card R.κ) → ℚ)) with he
  have hdim : Module.finrank ℚ ((Fin (Fintype.card R.κ₁) → ℚ) × (Fin (Fintype.card R.κ) → ℚ)) =
      Fintype.card (R.κ ⊕ R.κ₁) := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun, Fintype.card_sum, add_comm]
  have hrange : Module.finrank ℚ (LinearMap.range e) = Fintype.card R.κ₁ := by
    rw [he, LinearMap.range_comp, LinearMap.range_eq_top.mpr (fun x => ⟨(x, 0), rfl⟩), Submodule.map_top,
      LinearMap.finrank_range_of_inj (LinearMap.inl_injective), Module.finrank_fin_fun]
  have hidem : e ∘ₗ e = e := by
    ext x <;> simp [he]
  have hp : (0 : ℝ) < (Fintype.card (R.κ ⊕ R.κ₁) : ℝ) := by exact_mod_cast hpos
  refine ⟨hidem, by simp, by simp, hdim, ?_, (Fintype.card R.κ₁ : ℝ) / (Fintype.card (R.κ ⊕ R.κ₁) : ℝ), 0,
    (Fintype.card (R.κ ⊕ R.κ₁) : ℝ), le_refl _, by norm_num, hp, by positivity, le_refl _, le_refl _, le_refl _,
    ?_, ?_, ?_⟩
  · rw [show e + 0 - e ∘ₗ 0 = e by ext x <;> simp]; exact hrange
  · rw [hdim]; simp
  · rw [hrange, div_mul_cancel₀ _ hp.ne']; simp
  · simp
section Rec
open Formalism.BasicNotions Formalism.MainNotions
end Rec
section Inputs
open Formalism.BasicNotions Formalism.MainNotions
example (a b : ℕ) (hpos : 0 < a + b) :
    CountRec (k := ℚ) ((Fin b → ℚ) × (Fin a → ℚ)) ((LinearMap.inl ℚ _ _).comp (LinearMap.fst ℚ _ _)) 0 0
      ![(b : ℝ) / ((a + b : ℕ) : ℝ), 0] := by
  have hp : (0 : ℝ) < ((a + b : ℕ) : ℝ) := by exact_mod_cast hpos
  have hdim : Module.finrank ℚ ((Fin b → ℚ) × (Fin a → ℚ)) = a + b := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun, add_comm]
  have hrange : Module.finrank ℚ (LinearMap.range ((LinearMap.inl ℚ (Fin b → ℚ) (Fin a → ℚ)).comp
      (LinearMap.fst ℚ (Fin b → ℚ) (Fin a → ℚ)))) = b := by
    rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr (fun x => ⟨(x, 0), rfl⟩), Submodule.map_top,
      LinearMap.finrank_range_of_inj (LinearMap.inl_injective), Module.finrank_fin_fun]
  refine ⟨le_refl _, by norm_num, ((a + b : ℕ) : ℝ), hp, ?_, ?_, ?_⟩
  · rw [hdim]; simp
  · rw [hrange]
    simp only [Matrix.cons_val_zero, div_mul_cancel₀ _ hp.ne', sub_self, abs_zero, zero_mul, le_refl]
  · simp
end Inputs
section AllRowsIn
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders
end AllRowsIn
end Formalism.L2.GlobalTheoryTheory.ConcN


