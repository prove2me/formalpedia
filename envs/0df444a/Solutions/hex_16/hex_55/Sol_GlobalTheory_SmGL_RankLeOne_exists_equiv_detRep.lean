-- Prove2me | solution 1 for GlobalTheory.SmGL.RankLeOne.exists_equiv_detRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:45:24.92201+00:00
-- url     : https://prove2.me/submissions/defe0d1e-37df-47e4-adc6-b6d9d81d9adb

import Mathlib
import Definitions.hex_e8.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InstAddCommGroupTwo
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_c8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEquivDetCharacterOfIrreducibleRankLeOne
import Theorems.hex_ba.hex_88.Thm_GlobalTheory_SmGL_RankLeOne_scalar_det_of_subsingleton
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_a1.hex_66.Thm_GlobalTheory_JHMult_Step_not_le
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_87.hex_0e.Thm_GlobalTheory_SplitWeil_secondCountable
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
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar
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
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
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


section
noncomputable section
open GlobalTheory GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SmGL.Exponents ValuativeRel
namespace GlobalTheory.SmGL.RankLeOne
private theorem aeval_injective_of_sub_smul_injective {V : Type} [AddCommGroup V] [Module ℂ V] (T : Module.End ℂ V)
    (h : ∀ a : ℂ, Function.Injective (T - a • (1 : Module.End ℂ V))) (n : ℕ) :
    ∀ p : Polynomial ℂ, p.natDegree = n → p ≠ 0 → Function.Injective (Polynomial.aeval T p) := by
  induction n with
  | zero =>
    intro p hp hp0
    have hp' := Polynomial.eq_C_of_natDegree_eq_zero hp
    have hc : p.coeff 0 ≠ 0 := fun h0 => hp0 (by rw [hp', h0, map_zero])
    rw [hp', Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    intro x y hxy
    simp only [LinearMap.smul_apply, Module.End.one_apply] at hxy
    exact smul_right_injective V hc hxy
  | succ n ih =>
    intro p hp hp0
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p (by
      rw [Polynomial.degree_eq_natDegree hp0, hp]; exact_mod_cast Nat.succ_ne_zero n)
    have hfac := Polynomial.mul_divByMonic_eq_iff_isRoot.2 hr
    have hq0 : p /ₘ (Polynomial.X - Polynomial.C r) ≠ 0 := by
      intro hq
      rw [hq, mul_zero] at hfac
      exact hp0 hfac.symm
    have hqd : (p /ₘ (Polynomial.X - Polynomial.C r)).natDegree = n := by
      have hd := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hq0
      rw [hfac, hp, Polynomial.natDegree_X_sub_C] at hd
      omega
    rw [← hfac, map_mul]
    have h1 : Polynomial.aeval T (Polynomial.X - Polynomial.C r) = T - r • (1 : Module.End ℂ V) := by
      rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    rw [h1, Module.End.mul_eq_comp, LinearMap.coe_comp]
    exact (h r).comp (ih _ hqd hq0)
private theorem false_of_forall_sub_smul_bijective {V : Type} [AddCommGroup V] [Module ℂ V] {S : Set V}
    (hS : S.Countable) (hspan : Submodule.span ℂ S = ⊤) {v : V} (hv : v ≠ 0) (T : Module.End ℂ V)
    (h : ∀ a : ℂ, Function.Bijective (T - a • (1 : Module.End ℂ V))) : False := by
  classical
  have hX : ∀ a : ℂ, Polynomial.aeval T (Polynomial.X - Polynomial.C a) = T - a • (1 : Module.End ℂ V) := fun a => by
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
  have hf : ∀ a : ℂ, (T - a • (1 : Module.End ℂ V)) ((LinearEquiv.ofBijective (T - a • (1 : Module.End ℂ V)) (h a)).symm v) = v :=
    fun a => (LinearEquiv.ofBijective (T - a • (1 : Module.End ℂ V)) (h a)).apply_symm_apply v
  have hinj : ∀ p : Polynomial ℂ, p ≠ 0 → Function.Injective (Polynomial.aeval T p) :=
    fun p hp => aeval_injective_of_sub_smul_injective T (fun a => (h a).1) _ p rfl hp
  have hli : LinearIndependent ℂ (fun a : ℂ => (LinearEquiv.ofBijective (T - a • (1 : Module.End ℂ V)) (h a)).symm v) := by
    rw [linearIndependent_iff']
    intro s g hsum i hi
    have hP : ∀ j ∈ s, Polynomial.aeval T (∏ l ∈ s.erase j, (Polynomial.X - Polynomial.C l)) v =
        Polynomial.aeval T (∏ l ∈ s, (Polynomial.X - Polynomial.C l))
          ((LinearEquiv.ofBijective (T - j • (1 : Module.End ℂ V)) (h j)).symm v) := by
      intro j hj
      rw [← Finset.mul_prod_erase s (fun l => Polynomial.X - Polynomial.C l) hj,
        mul_comm (Polynomial.X - Polynomial.C j), map_mul, Module.End.mul_apply, hX, hf]
    set Q : Polynomial ℂ := ∑ j ∈ s, Polynomial.C (g j) *
      ∏ l ∈ s.erase j, (Polynomial.X - Polynomial.C l) with hQdef
    have hQ : Polynomial.aeval T Q v = 0 := by
      calc Polynomial.aeval T Q v
          = ∑ j ∈ s, g j • Polynomial.aeval T (∏ l ∈ s.erase j, (Polynomial.X - Polynomial.C l)) v := by
            rw [hQdef, map_sum, LinearMap.sum_apply]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [map_mul, Polynomial.aeval_C, Module.End.mul_apply, Module.algebraMap_end_apply]
        _ = Polynomial.aeval T (∏ l ∈ s, (Polynomial.X - Polynomial.C l))
              (∑ j ∈ s, g j • (LinearEquiv.ofBijective (T - j • (1 : Module.End ℂ V)) (h j)).symm v) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [map_smul, hP j hj]
        _ = 0 := by rw [hsum, map_zero]
    have hQ0 : Q = 0 := by
      by_contra hQne
      exact hv (hinj Q hQne (by rw [hQ, map_zero]))
    have hev : Q.eval i = g i * ∏ l ∈ s.erase i, (i - l) := by
      rw [hQdef, Polynomial.eval_finset_sum, Finset.sum_eq_single i]
      · rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      · intro j _ hji
        rw [Polynomial.eval_mul, Polynomial.eval_prod,
          Finset.prod_eq_zero (Finset.mem_erase.2 ⟨fun h' => hji h'.symm, hi⟩)
            (by rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]), mul_zero]
      · intro h'
        exact absurd hi h'
    have hne : ∏ l ∈ s.erase i, (i - l) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro l hl
      exact sub_ne_zero.2 fun h' => Finset.ne_of_mem_erase hl h'.symm
    rw [hQ0, Polynomial.eval_zero] at hev
    exact (mul_eq_zero.1 hev.symm).resolve_right hne
  have hle := hli.cardinal_le_rank
  have hr : Module.rank ℂ V ≤ Cardinal.mk S := by
    have h' := rank_span_le (R := ℂ) S
    rw [hspan, rank_top] at h'
    exact h'
  have hS' : Cardinal.mk S ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0_iff.2 hS.to_subtype
  have hC : Cardinal.mk ℂ ≤ Cardinal.aleph0 := (hle.trans hr).trans hS'
  rw [Cardinal.mk_complex] at hC
  exact absurd hC (not_le.2 Cardinal.aleph0_lt_continuum)
private theorem exists_eq_smul_one_of_intertwining {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    {σ : Representation ℂ G V} (hi : σ.IsIrreducible) {S : Set V} (hS : S.Countable)
    (hspan : Submodule.span ℂ S = ⊤) {v : V} (hv : v ≠ 0) (T : Module.End ℂ V)
    (hT : ∀ h x, T (σ h x) = σ h (T x)) : ∃ a : ℂ, T = a • (1 : Module.End ℂ V) := by
  by_contra hne
  push_neg at hne
  refine false_of_forall_sub_smul_bijective hS hspan hv T fun a => ?_
  have hU : ∀ h x, (T - a • (1 : Module.End ℂ V)) (σ h x) = σ h ((T - a • (1 : Module.End ℂ V)) x) := by
    intro h x
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, map_smul, hT]
  have hU0 : T - a • (1 : Module.End ℂ V) ≠ 0 := fun h0 => hne a (sub_eq_zero.1 h0)
  let K : Subrepresentation σ := ⟨LinearMap.ker (T - a • (1 : Module.End ℂ V)), fun h x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    rw [hU, hx, map_zero]⟩
  let R : Subrepresentation σ := ⟨LinearMap.range (T - a • (1 : Module.End ℂ V)), fun h x hx => by
    obtain ⟨y, rfl⟩ := hx
    exact ⟨σ h y, hU h y⟩⟩
  constructor
  · rcases hi.eq_bot_or_eq_top K with hK | hK
    · have hK' : LinearMap.ker (T - a • (1 : Module.End ℂ V)) = ⊥ := congrArg Subrepresentation.toSubmodule hK
      exact LinearMap.ker_eq_bot.1 hK'
    · have hK' : LinearMap.ker (T - a • (1 : Module.End ℂ V)) = ⊤ := congrArg Subrepresentation.toSubmodule hK
      exact absurd (LinearMap.ker_eq_top.1 hK') hU0
  · rcases hi.eq_bot_or_eq_top R with hR | hR
    · have hR' : LinearMap.range (T - a • (1 : Module.End ℂ V)) = ⊥ := congrArg Subrepresentation.toSubmodule hR
      exact absurd (LinearMap.range_eq_bot.1 hR') hU0
    · have hR' : LinearMap.range (T - a • (1 : Module.End ℂ V)) = ⊤ := congrArg Subrepresentation.toSubmodule hR
      exact LinearMap.range_eq_top.1 hR'
end GlobalTheory.SmGL.RankLeOne
end
end

set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SmGL.Exponents ValuativeRel
open GlobalTheory GlobalTheory.SmGL GlobalTheory.SmGL.RankLeOne
namespace GlobalTheory.SmGL.RankLeOne
theorem _root_.solution (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (c : Type) [Fintype c] [DecidableEq c] [Subsingleton c] (V : Type) [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (GL c k) V) (hs : IsSmooth σ) (hi : σ.IsIrreducible) :
    ∃ ψ : kˣ →* ℂˣ, IsSmoothChar ψ ∧ Nonempty (σ.Equiv (detRep c ψ)) := by
  classical
  haveI := hi
  have hcomm : ∀ g h : GL c k, g * h = h * g := by
    intro g h
    calc g * h = Matrix.GeneralLinearGroup.scalar c (Matrix.GeneralLinearGroup.det g) *
          Matrix.GeneralLinearGroup.scalar c (Matrix.GeneralLinearGroup.det h) := by
          rw [scalar_det_of_subsingleton, scalar_det_of_subsingleton]
      _ = Matrix.GeneralLinearGroup.scalar c (Matrix.GeneralLinearGroup.det h) *
          Matrix.GeneralLinearGroup.scalar c (Matrix.GeneralLinearGroup.det g) := by
          rw [← map_mul (Matrix.GeneralLinearGroup.scalar c), ← map_mul (Matrix.GeneralLinearGroup.scalar c),
            mul_comm (Matrix.GeneralLinearGroup.det g)]
      _ = h * g := by rw [scalar_det_of_subsingleton, scalar_det_of_subsingleton]

  obtain ⟨v, hv⟩ : ∃ v : V, v ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    haveI : Subsingleton V := ⟨fun x y => by rw [hcon x, hcon y]⟩
    apply (bot_ne_top : (⊥ : Subrepresentation σ) ≠ ⊤)
    apply Subrepresentation.toSubmodule_injective
    exact (Submodule.eq_bot_of_subsingleton (p := (⊤ : Submodule ℂ V))).symm

  let O : Subrepresentation σ := ⟨Submodule.span ℂ (Set.range fun g : GL c k => σ g v), fun h x hx => by
    have hle : Submodule.map (σ h) (Submodule.span ℂ (Set.range fun g : GL c k => σ g v)) ≤
        Submodule.span ℂ (Set.range fun g : GL c k => σ g v) := by
      rw [Submodule.map_span]
      apply Submodule.span_mono
      rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
      exact ⟨h * g, by simp only [map_mul, Module.End.mul_apply]⟩
    exact hle (Submodule.mem_map_of_mem hx)⟩
  have hO : Submodule.span ℂ (Set.range fun g : GL c k => σ g v) = ⊤ := by
    rcases hi.eq_bot_or_eq_top O with h0 | h0
    · have h0' : Submodule.span ℂ (Set.range fun g : GL c k => σ g v) = ⊥ :=
        congrArg Subrepresentation.toSubmodule h0
      have hvm : v ∈ Submodule.span ℂ (Set.range fun g : GL c k => σ g v) :=
        Submodule.subset_span ⟨1, by simp only [map_one, Module.End.one_apply]⟩
      rw [h0', Submodule.mem_bot] at hvm
      exact absurd hvm hv
    · exact congrArg Subrepresentation.toSubmodule h0

  haveI : SecondCountableTopology k := GlobalTheory.SplitWeil.secondCountable k
  haveI : SecondCountableTopology kᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
  haveI : SecondCountableTopology kˣ := Units.isEmbedding_embedProduct.isInducing.secondCountableTopology
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense kˣ
  have hsc : Continuous (Matrix.GeneralLinearGroup.scalar c : kˣ → GL c k) := by
    unfold Matrix.GeneralLinearGroup.scalar
    apply Continuous.units_map
    show Continuous fun x : k => Matrix.scalar c x
    simp only [Matrix.scalar_apply]
    exact Continuous.matrix_diagonal (continuous_pi fun _ => continuous_id)
  have hsub : ∀ g : GL c k,
      σ g v ∈ (fun x : kˣ => σ (Matrix.GeneralLinearGroup.scalar c x) v) '' D := by
    intro g
    have hgx : Matrix.GeneralLinearGroup.scalar c (Matrix.GeneralLinearGroup.det g) = g :=
      scalar_det_of_subsingleton g
    generalize Matrix.GeneralLinearGroup.det g = x at hgx
    have hUo : IsOpen {y : kˣ | σ (Matrix.GeneralLinearGroup.scalar c (x⁻¹ * y)) v = v} :=
      (hs v).preimage (hsc.comp (continuous_mul_left x⁻¹))
    have hxU : x ∈ {y : kˣ | σ (Matrix.GeneralLinearGroup.scalar c (x⁻¹ * y)) v = v} := by
      show σ (Matrix.GeneralLinearGroup.scalar c (x⁻¹ * x)) v = v
      rw [inv_mul_cancel, map_one, map_one, Module.End.one_apply]
    obtain ⟨d, hdU, hdD⟩ := hD.inter_open_nonempty _ hUo ⟨x, hxU⟩
    have hdU' : σ (Matrix.GeneralLinearGroup.scalar c (x⁻¹ * d)) v = v := hdU
    refine ⟨d, hdD, ?_⟩
    show σ (Matrix.GeneralLinearGroup.scalar c d) v = σ g v
    have hsplit : Matrix.GeneralLinearGroup.scalar c d = Matrix.GeneralLinearGroup.scalar c x *
        Matrix.GeneralLinearGroup.scalar c (x⁻¹ * d) := by
      rw [← map_mul, mul_inv_cancel_left]
    rw [hsplit, map_mul, Module.End.mul_apply, hdU', hgx]
  have hspan : Submodule.span ℂ ((fun x : kˣ => σ (Matrix.GeneralLinearGroup.scalar c x) v) '' D) = ⊤ := by
    refine top_unique ?_
    rw [← hO]
    apply Submodule.span_mono
    rintro _ ⟨g, rfl⟩
    exact hsub g

  have hscal : ∀ g : GL c k, ∃ a : ℂ, σ g = a • (1 : Module.End ℂ V) := fun g =>
    exists_eq_smul_one_of_intertwining hi (hDc.image _) hspan hv (σ g) fun h x => by
      show (σ g * σ h) x = (σ h * σ g) x
      rw [← map_mul, ← map_mul, hcomm g h]

  have hline : Submodule.span ℂ {v} = ⊤ := by
    let L : Subrepresentation σ := ⟨Submodule.span ℂ {v}, fun g x hx => by
      obtain ⟨a, ha⟩ := hscal g
      rw [ha, LinearMap.smul_apply, Module.End.one_apply]
      exact Submodule.smul_mem _ a hx⟩
    rcases hi.eq_bot_or_eq_top L with h0 | h0
    · have h0' : Submodule.span ℂ {v} = ⊥ := congrArg Subrepresentation.toSubmodule h0
      rw [Submodule.span_singleton_eq_bot] at h0'
      exact absurd h0' hv
    · exact congrArg Subrepresentation.toSubmodule h0
  have hmem : ∀ x : V, ∃ t : ℂ, t • v = x := fun x =>
    Submodule.mem_span_singleton.1 (by rw [hline]; exact Submodule.mem_top)
  choose a ha using fun g : GL c k => hmem (σ g v)
  have ha1 : a 1 = 1 := smul_left_injective ℂ hv (by
    show a 1 • v = (1 : ℂ) • v
    rw [ha, map_one, Module.End.one_apply, one_smul])
  have hmul : ∀ g h, a (g * h) = a g * a h := fun g h => smul_left_injective ℂ hv (by
    show a (g * h) • v = (a g * a h) • v
    rw [ha, map_mul, Module.End.mul_apply, ← ha h, map_smul, ← ha g, smul_smul, mul_comm])
  let χ : GL c k →* ℂ := { toFun := a, map_one' := ha1, map_mul' := hmul }
  let e₀ : ℂ ≃ₗ[ℂ] V :=
    (LinearEquiv.toSpanNonzeroSingleton ℂ V v hv).trans (LinearEquiv.ofTop _ hline)
  have he₀ : ∀ t : ℂ, e₀.symm (t • v) = t := fun t => by
    have h1 : e₀ t = t • v := by
      simp only [e₀, LinearEquiv.trans_apply, LinearEquiv.ofTop_apply,
        LinearEquiv.toSpanNonzeroSingleton_apply]
    rw [← h1, LinearEquiv.symm_apply_apply]
  refine ⟨(χ.comp (Matrix.GeneralLinearGroup.scalar c)).toHomUnits, ?_, ?_⟩
  ·
    have hker : (((χ.comp (Matrix.GeneralLinearGroup.scalar c)).toHomUnits).ker : Set kˣ) =
        (Matrix.GeneralLinearGroup.scalar c) ⁻¹' {g | σ g v = v} := by
      ext x
      simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_preimage, Set.mem_setOf_eq]
      rw [Units.ext_iff, MonoidHom.coe_toHomUnits, Units.val_one]
      show a (Matrix.GeneralLinearGroup.scalar c x) = 1 ↔ _
      rw [← ha]
      constructor
      · intro h1
        rw [h1, one_smul]
      · intro h1
        exact smul_left_injective ℂ hv (show _ • v = (1 : ℂ) • v by rw [h1, one_smul])
    unfold IsSmoothChar
    rw [hker]
    exact (hs v).preimage hsc
  ·
    refine ⟨Representation.Equiv.mk e₀.symm fun g => ?_⟩
    apply LinearMap.ext
    intro x
    obtain ⟨t, rfl⟩ := hmem x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [map_smul, ← ha g, smul_smul, he₀, he₀, GlobalTheory.SmGL.detRep, GlobalTheory.SmGL.ofChar_apply,
      GlobalTheory.SmGL.detChar_apply, MonoidHom.coe_toHomUnits, MonoidHom.comp_apply, scalar_det_of_subsingleton]
    exact mul_comm _ _
end GlobalTheory.SmGL.RankLeOne
