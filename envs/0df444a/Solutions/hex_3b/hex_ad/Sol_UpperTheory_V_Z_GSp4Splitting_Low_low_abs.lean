-- Prove2me | solution 1 for UpperTheory.V.Z.GSp4Splitting.Low.low_abs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:38:40.445431+00:00
-- url     : https://prove2.me/submissions/957d0a53-7a9c-4fe4-8227-21cb359b1f8a

import Definitions.hex_bd.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_LowTypeA
import Definitions.hex_dd.hex_6b.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_PTensorGK
import Definitions.hex_7c.hex_73.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_PTensorGl
import Definitions.hex_74.hex_50.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_PLieInv
import Definitions.hex_83.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_LowTypeB
import Theorems.hex_85.hex_30.Thm_UpperTheory_V_Z_GSp4Splitting_Low_sum_ev
import Theorems.hex_7a.hex_84.Thm_UpperTheory_V_Z_GSp4Splitting_Low_exists_high
import Theorems.hex_50.hex_f6.Thm_UpperTheory_V_Z_GSp4Splitting_Low_eq_zero_of_anti
import Theorems.hex_bd.hex_99.Thm_UpperTheory_V_Z_GSp4Splitting_Low_altPair_swap
import Theorems.hex_58.hex_f2.Thm_UpperTheory_V_Z_GSp4Splitting_Low_altPair_col
import Theorems.hex_b6.hex_1b.Thm_UpperTheory_V_Z_GSp4Splitting_Low_shape_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_3b.hex_50.Thm_GlobalTheory_OpTrace_IsTraceClass_add
import Theorems.hex_e7.hex_e9.Thm_GlobalTheory_Orb_HasOrbInt_add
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
import Theorems.hex_c1.hex_08.Thm_PositivityTheory_Rg_Cz_lieInv_holds
import Theorems.hex_2d.hex_ee.Thm_PositivityTheory_Rg_Cz_lift_apply
import Theorems.hex_ce.hex_90.Thm_PositivityTheory_Rg_Cz_pm_apply
import Theorems.hex_9d.hex_d9.Thm_PositivityTheory_Rg_Cz_pm_one
import Theorems.hex_96.hex_70.Thm_PositivityTheory_Rg_Cz_tE_apply
import Theorems.hex_f4.hex_c9.Thm_PositivityTheory_Rg_Cz_tensorGK_of
import Theorems.hex_5b.hex_da.Thm_PositivityTheory_Rg_Cz_tensorGl_holds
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
import Theorems.hex_ed.hex_3c.Thm_UpperTheory_V_Z_GSp4Splitting_Low_Cone_add
import Theorems.hex_ac.hex_9d.Thm_UpperTheory_V_Z_GSp4Splitting_Low_cone_cols
import Theorems.hex_9c.hex_22.Thm_UpperTheory_V_Z_GSp4Splitting_Low_cone_pairs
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
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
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
attribute [local simp] PositivityTheory.Rg.Cz.lift_apply
attribute [local simp] PositivityTheory.Rg.Cz.pm_apply
attribute [local simp] PositivityTheory.Rg.Cz.pm_one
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
open Finset PositivityTheory.RgBcC.RealD PositivityTheory.Rg.Cz Formalism.REAL
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.GSp4Splitting UpperTheory.V.Z.GSp4Splitting.Low
variable {n : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M]
namespace UpperTheory.V.Z.GSp4Splitting.Low
theorem _root_.solution {ι Γ : Type} [Fintype ι] [DecidableEq ι] [Group Γ] [TopologicalSpace Γ] (bar : ι → ι)
    (κ : ι → Γ → Matrix (Fin n) (Fin n) ℂ) (E : ι → Fin n → Fin n → Module.End ℂ M) (ρ : Γ → Module.End ℂ M)
    (hK : IsKD bar κ) (hG : IsGK bar κ E ρ) (l : ι → Fin n → ℤ) (s : ℤ) (hd : KTypeData bar κ ρ l s) (τ : ι)
    (lam : Fin n → ℤ) (hlam : Antitone lam) (h1 : ∀ a, l τ a = lam a - (a : ℕ))
    (h2 : ∀ a, l (bar τ) a = -lam a - ((n : ℤ) - 1) + (a : ℕ)) :
    ∃ (ν : Fin n → ℝ) (ψ : M), ψ ≠ 0 ∧ KHighest (fun _ => true) (fun a b => E τ a b - E (bar τ) b a) ν ψ ∧
      Cone (m0 lam - ν) := by
  obtain ⟨q, N, lab, col, b, tl, η, hcl, hb, htl, hsh, hinv, hanti, h0⟩ := hd
  have hT := tensorGK_of tensorGl_holds n M ι Γ bar κ E ρ hK hG _ (lab3 bar lab tl)
  have inv : ∀ γ, actT (lab3 bar lab tl) κ ρ γ (altPair tl η) = altPair tl η := fun γ => by
    simp only [altPair, LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_smul]
    refine sum_congr rfl fun σ hσ => ?_
    have hσ' : ∀ p, tl (σ p) = tl p := by simpa only [colG, mem_filter, mem_univ, true_and] using hσ
    have hc := hT.2 (dbl σ) (fun p => by
      rcases p with p | p | p
      · rfl
      · exact hσ' p
      · exact congrArg bar (hσ' p)) γ
    rw [← Module.End.mul_apply, ← hc.eq, Module.End.mul_apply, hinv]
  have lie := lieInv_holds n _ ι Γ bar κ _ _ hK hT.1 0 (altPair tl η) (fun γ => by simp [inv]) τ
  have dis : Disjoint (fib (lab3 bar lab tl) τ) (fib (lab3 bar lab tl) (bar τ)) :=
    disjoint_left.2 fun p h h' => hK.ne τ ((mem_filter.1 h').2.symm.trans (mem_filter.1 h).2)
  obtain ⟨I, hI, hH⟩ := exists_high _ _ dis (fun a b => E τ a b - E (bar τ) b a) _ h0 fun a c I => by
    have e := congrFun (lie a c) I
    simp only [Pi.zero_apply, sub_self, Int.cast_zero, zero_smul, ite_self, Pi.sub_apply, tE_apply] at e
    rw [LinearMap.sub_apply, ← sub_eq_zero]
    refine Eq.trans ?_ e
    abel
  refine ⟨_, _, hI, hH, ?_⟩
  have hIc : ∀ p p', col p = col p' → I (.inl p) = I (.inl p') → p = p' := fun p p' hc e => by
    by_contra hne
    refine hI (eq_zero_of_anti _ _ (altPair_col tl p p' η (hanti p p' hc hne)) I (funext fun x => ?_))
    exact Equiv.apply_swap_eq_self e x
  have hIp : ∀ k k', tl k = tl k' → I (.inr (.inl k)) = I (.inr (.inl k')) → I (.inr (.inr k)) = I (.inr (.inr k')) →
      k = k' := fun k k' hc e e' => by
    by_contra hne
    refine hI (eq_zero_of_anti _ _ (altPair_swap tl k k' hne hc η) I (funext fun x => ?_))
    rcases x with x | x | x
    · rfl
    · exact Equiv.apply_swap_eq_self (v := fun k => I (.inr (.inl k))) e x
    · exact Equiv.apply_swap_eq_self (v := fun k => I (.inr (.inr k))) e' x
  have hbar : ∀ t t', bar t = bar t' ↔ t = t' := fun t t' =>
    ⟨fun h => by rw [← hK.invol t, h, hK.invol], congrArg bar⟩
  have split : ∀ t, ∑ p ∈ fib (lab3 bar lab tl) t, ev (I p) = ∑ p ∈ fib lab t, ev (I (.inl p)) +
      (∑ k ∈ fib tl t, ev (I (.inr (.inl k))) + ∑ k ∈ fib tl (bar t), ev (I (.inr (.inr k)))) := fun t => by
    have e : ∀ k, bar (tl k) = t ↔ tl k = bar t := fun k => by rw [← hbar (tl k) (bar t), hK.invol]
    rw [fib, fib, fib, fib, sum_filter, sum_filter, sum_filter, sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
    exact congrArg₂ _ rfl (congrArg₂ _ rfl (sum_congr rfl fun k _ => if_congr (e k) rfl rfl))
  have sat : ∀ t p p', col p = col p' → p ∈ fib lab t → p' ∈ fib lab t := fun t p p' hc h =>
    mem_filter.2 ⟨mem_univ _, (hcl p p' hc).symm.trans (mem_filter.1 h).2⟩
  have c1 := (cone_cols col b (fun p => I (.inl p)) _ (sat τ) hb hIc).1
  have c2 := (cone_cols col b (fun p => I (.inl p)) _ (sat (bar τ)) hb hIc).2
  have c3 : Cone ((fun a : Fin n => ((n : ℝ) - 1) - 2 * (a : ℕ)) -
      (∑ k ∈ fib tl τ, (ev (I (.inr (.inr k))) - ev (I (.inr (.inl k)))) +
        ∑ k ∈ fib tl (bar τ), (ev (I (.inr (.inl k))) - ev (I (.inr (.inr k)))))) := by
    by_cases he : fib tl τ = ∅
    · rw [he, sum_empty, zero_add]
      exact cone_pairs _ (fun k => (I (.inr (.inl k)), I (.inr (.inr k)))) fun k hk k' hk' e =>
        hIp k k' ((mem_filter.1 hk).2.trans (mem_filter.1 hk').2.symm) (congrArg Prod.fst e) (congrArg Prod.snd e)
    · obtain ⟨k₀, hk₀⟩ := nonempty_iff_ne_empty.2 he
      have he' : fib tl (bar τ) = ∅ := eq_empty_of_forall_notMem fun k hk =>
        htl k k₀ ((mem_filter.1 hk).2.trans (congrArg bar (mem_filter.1 hk₀).2.symm))
      rw [he', sum_empty, add_zero]
      exact cone_pairs _ (fun k => (I (.inr (.inr k)), I (.inr (.inl k)))) fun k hk k' hk' e =>
        hIp k k' ((mem_filter.1 hk).2.trans (mem_filter.1 hk').2.symm) (congrArg Prod.snd e) (congrArg Prod.fst e)
  have labc : ∀ t p p', col p = col p' → lab p = t → lab p' = t := fun t p p' hc h => (hcl p p' hc).symm.trans h
  have s1 : ∀ a, (∑ p ∈ fib lab τ, ev (b p)) a = (s : ℝ) - lam a := fun a => by
    obtain ⟨w, hw⟩ := hsh τ
    have e := shape_eq col b hb (fun p => lab p = τ) (labc τ) (fun i => s - lam i + (i : ℕ))
      (fun i j hij => by
        have := hlam hij.le
        have : (i : ℕ) < j := hij
        simp only
        omega) (fun i => s - l τ i) (Equiv.refl _) (fun i => by simp only [h1, Equiv.refl_apply]; ring) w hw a
    rw [sum_ev, fib, filter_filter]
    exact_mod_cast (add_right_cancel e).symm
  have s2 : ∀ a, (∑ p ∈ fib lab (bar τ), ev (b p).rev) a = (s : ℝ) + lam a := fun a => by
    obtain ⟨w, hw⟩ := hsh (bar τ)
    have e := shape_eq col b hb (fun p => lab p = bar τ) (labc _) (fun i => s + lam i.rev + (i : ℕ))
      (fun i j hij => by
        have := hlam (Fin.rev_le_rev.2 hij.le)
        have : (i : ℕ) < j := hij
        simp only
        omega) (fun i => s - l (bar τ) i) Fin.revPerm (fun i => by
          have := i.2
          simp only [h2, Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev]
          omega) w hw a.rev
    rw [sum_ev, fib, filter_filter]
    simp only [Fin.rev_rev] at e
    simp only [Fin.rev_eq_iff]
    exact_mod_cast (add_right_cancel e).symm
  convert (c1.add c2).add c3 using 1
  funext a
  simp only [split, hK.invol, sum_sub_distrib, Pi.add_apply, Pi.sub_apply, s1, s2, m0]
  ring
end UpperTheory.V.Z.GSp4Splitting.Low
