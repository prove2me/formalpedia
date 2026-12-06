-- Prove2me | solution 1 for Formalism.L2.KerInert.FrLocB.exists_loc_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T18:46:50.060723+00:00
-- url     : https://prove2.me/submissions/104766b2-5aa4-4fc2-adc4-760939660f94

import Definitions.hex_4c.hex_e7.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsFrONB
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_8b.hex_a2.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PSelfDual
import Definitions.hex_a8.hex_cd.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FrLocB
import Theorems.hex_ce.hex_6d.Thm_Formalism_L2_KerInert_FrLocB_Sp_le
import Theorems.hex_42.hex_df.Thm_Formalism_L2_KerInert_FrLocB_nat_of_Sp
import Theorems.hex_48.hex_f9.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_add
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_38.hex_03.Thm_Formalism_ELL_VeluCoordinateMaps_mem
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_0c.hex_c1.Thm_Formalism_FG_InjVAux_HasOrd_add
import Theorems.hex_e6.hex_18.Thm_Formalism_FG_InvIntVAux_Low_add
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_82.hex_7f.Thm_Formalism_G_LogP_hs2
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_13.hex_72.Thm_Formalism_InvariantFactorPaths_G7_GramFrameCompositionLinFacts_hs2
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_b6.hex_48.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_add
import Theorems.hex_6e.hex_3b.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_smul
import Theorems.hex_4d.hex_06.Thm_Formalism_L2_Th1_C_JetSubstitutionLemmas_hs1
import Theorems.hex_88.hex_50.Thm_Formalism_L2_Th1_D_Pair_hs2
import Theorems.hex_28.hex_3b.Thm_Formalism_L2_Th1_E_AnaSys_Rd_add
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_f2.hex_51.Thm_Formalism_L2_Th1_F_TaylorWp_T_add
import Theorems.hex_68.hex_8a.Thm_Formalism_LT_InvIntP_Low_add
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero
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
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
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
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.FrLocB
open NumberField
variable {K : Type*} [Field K] [NumberField K]
attribute [local instance] spanPrime
namespace Formalism.L2.KerInert.FrLocB
theorem _root_.solution {V : Type*} [AddCommGroup V] [Module K V] (p : ℕ) [hp : Fact p.Prime]
    (A : AddSubgroup V) (hfg : A.FG) (hO : ∀ (c : 𝓞 K) (y : V), y ∈ A → ((c : K)) • y ∈ A) :
    ∃ (n : ℕ) (b : Fin n → V), LinearIndependent K b ∧
      (∀ i, ∃ s : ℕ, Nat.Coprime s p ∧ (s : K) • b i ∈ A) ∧
      ∀ y ∈ A, ∃ s : ℕ, Nat.Coprime s p ∧ ∃ c : Fin n → 𝓞 K, (s : K) • y = ∑ i, ((c i : K)) • b i := by
  classical
  obtain ⟨T, hT⟩ := hfg
  have hS := Sp_le (K := K) p
  let R := Localization.subalgebra.ofField K (Sp K p) hS
  haveI : IsDedekindDomain R := IsLocalization.isDedekindDomain (𝓞 K) hS R
  have hp0 : Ideal.span {(p : ℤ)} ≠ ⊥ := by simp [hp.out.ne_zero]
  haveI : IsPrincipalIdealRing R :=
    IsDedekindDomain.isPrincipalIdealRing_localization_over_prime (𝓞 K) (Ideal.span {(p : ℤ)}) hp0 (Sₚ := R)
  haveI : IsScalarTower R K V := IsScalarTower.of_algebraMap_smul (fun r v => rfl)
  let M : Submodule R V := Submodule.span R (T : Set V)
  haveI : Module.Finite R M := Module.Finite.span_of_finite R T.finite_toSet
  haveI : Module.IsTorsionFree R V := ⟨fun r hr x y h => by
    have hr0 : (r : K) ≠ 0 := fun h0 => hr.ne_zero (Subtype.ext h0)
    exact smul_right_injective V hr0 h⟩
  haveI : Module.IsTorsionFree R M :=
    Function.Injective.moduleIsTorsionFree M.subtype Subtype.val_injective (fun r m => rfl)
  obtain ⟨n, bas⟩ := Module.basisOfFiniteTypeTorsionFree' (R := R) (M := M)
  have natsmul : ∀ (s : ℕ) (y : V), y ∈ A → (s : K) • y ∈ A := fun s y hy => by
    rw [Nat.cast_smul_eq_nsmul]; exact A.nsmul_mem hy s
  have key : ∀ x ∈ M, ∃ s : ℕ, Nat.Coprime s p ∧ (s : K) • x ∈ A := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact ⟨1, Nat.coprime_one_left p, by rw [Nat.cast_one, one_smul, ← hT]; exact AddSubgroup.subset_closure hy⟩
    | zero => exact ⟨1, Nat.coprime_one_left p, by rw [smul_zero]; exact A.zero_mem⟩
    | add x y _ _ h1 h2 =>
      obtain ⟨s1, hs1, m1⟩ := h1
      obtain ⟨s2, hs2, m2⟩ := h2
      refine ⟨s1 * s2, Nat.Coprime.mul_left hs1 hs2, ?_⟩
      have e : ((s1 * s2 : ℕ) : K) • (x + y) = (s2 : K) • ((s1 : K) • x) + (s1 : K) • ((s2 : K) • y) := by
        rw [smul_add, smul_smul, smul_smul, Nat.cast_mul, mul_comm (s2 : K) (s1 : K)]
      rw [e]
      exact A.add_mem (natsmul _ _ m1) (natsmul _ _ m2)
    | smul r x _ h =>
      obtain ⟨s, hs, m⟩ := h
      obtain ⟨⟨a, t⟩, hat⟩ := IsLocalization.surj (Sp K p) r
      obtain ⟨s0, hs0, u, hu⟩ := nat_of_Sp (K := K) t.2
      refine ⟨s0 * s, Nat.Coprime.mul_left hs0 hs, ?_⟩
      have hatK : (r : K) * ((t : 𝓞 K) : K) = ((a : 𝓞 K) : K) := congrArg Subtype.val hat
      have hs0K : ((s0 : ℕ) : K) = ((u : 𝓞 K) : K) * ((t : 𝓞 K) : K) := by
        rw [← map_natCast (algebraMap (𝓞 K) K) s0, hu, map_mul]
      have e : ((s0 * s : ℕ) : K) • (r • x) = (((u * a : 𝓞 K)) : K) • ((s : K) • x) := by
        show ((s0 * s : ℕ) : K) • ((r : K) • x) = _
        rw [smul_smul, smul_smul, Nat.cast_mul, hs0K]
        congr 1
        rw [show (((u * a : 𝓞 K)) : K) = ((u : 𝓞 K) : K) * ((a : 𝓞 K) : K) from rfl, ← hatK]
        ring
      rw [e]
      exact hO _ _ m
  refine ⟨n, fun i => (bas i : V), ?_, fun i => key _ (bas i).2, ?_⟩
  · have h1 : LinearIndependent R (M.subtype ∘ bas) := bas.linearIndependent.map' M.subtype (Submodule.ker_subtype M)
    exact (LinearIndependent.iff_fractionRing (R := R) (K := K)).1 h1
  · intro y hy
    have hyM : y ∈ M := by
      rw [← hT] at hy
      exact (AddSubgroup.closure_le M.toAddSubgroup).2 (fun z hz => Submodule.subset_span hz) hy
    have hsum := congrArg Subtype.val (bas.sum_repr ⟨y, hyM⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at hsum
    obtain ⟨t, ht⟩ := IsLocalization.exist_integer_multiples_of_finite (Sp K p) (fun i => bas.repr ⟨y, hyM⟩ i)
    choose a ha using ht
    obtain ⟨s0, hs0, u, hu⟩ := nat_of_Sp (K := K) t.2
    refine ⟨s0, hs0, fun i => u * a i, ?_⟩
    have hs0K : ((s0 : ℕ) : K) = ((u : 𝓞 K) : K) * ((t : 𝓞 K) : K) := by
      rw [← map_natCast (algebraMap (𝓞 K) K) s0, hu, map_mul]
    have haK : ∀ i, ((a i : 𝓞 K) : K) = ((t : 𝓞 K) : K) * ((bas.repr ⟨y, hyM⟩ i : R) : K) := by
      intro i
      have := congrArg Subtype.val (ha i)
      exact this
    conv_lhs => rw [← hsum]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    show ((s0 : ℕ) : K) • (((bas.repr ⟨y, hyM⟩ i : R) : K) • (bas i : V)) = _
    rw [smul_smul, hs0K]
    congr 1
    rw [show (((u * a i : 𝓞 K)) : K) = ((u : 𝓞 K) : K) * ((a i : 𝓞 K) : K) from rfl, haK i]
    ring
end Formalism.L2.KerInert.FrLocB
