-- Prove2me | solution 1 for CompanionTheory.Lime.T3.kFiniteWordBound_indefUnitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T16:57:52.261082+00:00
-- url     : https://prove2.me/submissions/cbc143f8-d6a3-4171-ad1b-ae4394a1ba0e

import Definitions.hex_0f.hex_f9.Def_Development_WeilBound_CoreStatements_BranchingTraces_HeBranching
import Definitions.hex_64.hex_7b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_EquivSigLamOfIsDS
import Definitions.hex_f0.hex_a6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsLowK
import Definitions.hex_76.hex_c1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_CasimirGapAtNoncompactWeight
import Definitions.hex_e1.hex_b8.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_KFiniteWordBoundIndefUnitary
import Theorems.hex_b9.hex_c7.Thm_CompanionTheory_Lime_T3_norm_actM_le
import Theorems.hex_37.hex_1a.Thm_CompanionTheory_Lime_T3_layer_bound
import Theorems.hex_5f.hex_a7.Thm_CompanionTheory_Lime_T3_actM_mem_layer
import Theorems.hex_45.hex_d5.Thm_CompanionTheory_Lime_T3_le_four_mul
import Theorems.hex_a1.hex_fb.Thm_CompanionTheory_Lime_T3_stdGap_of
import Theorems.hex_89.hex_9e.Thm_CompanionTheory_Lime_T3_dsigC_eq_actM
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d3.hex_db.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_kStable
import Theorems.hex_23.hex_0b.Thm_ReciprocityTheory_ChartRestriction_DS_casU_eq_casimir
import Theorems.hex_60.hex_43.Thm_ReciprocityTheory_ChartRestriction_DS_exists_isKHWVec_of_isKTypeOf
import Theorems.hex_30.hex_f6.Thm_ReciprocityTheory_ChartRestriction_DS_isDS_props_of_gap
import Theorems.hex_1d.hex_d7.Thm_ReciprocityTheory_ChartRestriction_DS_isDerivedOn_smE
import Theorems.hex_2b.hex_6a.Thm_ReciprocityTheory_ChartRestriction_DS_isInfUnitary_of_isDerivedOn
import Theorems.hex_78.hex_d8.Thm_ReciprocityTheory_ChartRestriction_DS_isKStableSub_of_kStable
import Theorems.hex_fd.hex_bf.Thm_ReciprocityTheory_ChartRestriction_DS_kLowSpan_kIrrHW
import Theorems.hex_bb.hex_af.Thm_ReciprocityTheory_ChartRestriction_DS_kLowSpan_kStable
import Theorems.hex_95.hex_e6.Thm_ReciprocityTheory_ChartRestriction_DS_kLowSpan_le
import Theorems.hex_b7.hex_c5.Thm_ReciprocityTheory_ChartRestriction_DS_kStable_of_isKStableSub
import Theorems.hex_ca.hex_b9.Thm_ReciprocityTheory_ChartRestriction_DS_mem_smD_iff
import Theorems.hex_be.hex_38.Thm_ReciprocityTheory_ChartRestriction_DS_norm_actM_le
import Theorems.hex_b8.hex_f6.Thm_ReciprocityTheory_ChartRestriction_DS_prFst_apply
import Theorems.hex_93.hex_2f.Thm_ReciprocityTheory_ChartRestriction_DS_prSnd_apply
import Theorems.hex_d8.hex_bb.Thm_ReciprocityTheory_ChartRestriction_DS_self_mem_kLowSpan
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
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.prFst_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.prSnd_apply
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
open Matrix Finset ReciprocityTheory.ChartRestriction.DS
open scoped InnerProductSpace
open CompanionTheory CompanionTheory.Lime CompanionTheory.Lime.T3
namespace CompanionTheory.Lime.T3
theorem _root_.solution : PositivityTheory.UnitaryDecomposition.WordBd := by
  unfold PositivityTheory.UnitaryDecomposition.WordBd
  intro m ε lam B H _ _ π hm hl hDS hB hg v hv
  have hm1 : 1 ≤ m := by omega
  haveI : CompleteSpace H := hDS.1
  have hπ : IsURepOn (UJset ε) π := hDS.2.2.1
  have hD := isDerivedOn_smE hπ
  have hGl : IsGlRep (smE ε π) := hD.glRep
  have hIU : IsInfUnitary ε (smE ε π) := isInfUnitary_of_isDerivedOn hπ hD
  have hm3 : (1:ℝ) ≤ m := by exact_mod_cast hm1
  have hgap : 2 * (m:ℝ) ^ 3 + 1 ≤ 100 * (m:ℝ) ^ 3 := by
    have h1 : (1:ℝ) ≤ (m:ℝ) ^ 3 := one_le_pow₀ hm3
    linarith
  have hstd : StdGap ε lam := stdGap_of hm1 hl hg hgap
  obtain ⟨_, h', hg', hlt⟩ := hstd
  obtain ⟨hcasS, huniq, _, hsmooth, _⟩ := isDS_props_of_gap m ε lam hl h' hg' hlt H π hDS
  obtain ⟨S0, hS0⟩ := hDS.2.2.2.2.2.1
  have hsub : Formalism.MainNotions.S.lowKSub ε lam π = S0 := by
    have hset : {S : Submodule ℂ H | Formalism.MainNotions.S.IsKTypeOf ε π (Formalism.QuantumDeterminants.lowK ε lam) S} = {S0} := by
      ext S
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      exact ⟨fun h => huniq S S0 h hS0, fun h => h ▸ hS0⟩
    unfold Formalism.MainNotions.S.lowKSub
    rw [hset, sSup_singleton]
  rw [hsub] at hv
  have hsm0 : ∀ u ∈ S0, IsSmoothVecU ε π u := hsmooth S0 hS0.1 hS0.2.1
  have hS0le : S0 ≤ smD ε π := fun u hu => (mem_smD_iff ε π u).2 (hsm0 u hu)
  obtain ⟨w, hwS, hw0, hwk⟩ := exists_isKHWVec_of_isKTypeOf hπ hD hS0 hS0le
  let T : Submodule ℂ (smD ε π) := S0.comap (smD ε π).subtype
  have hTfd : FiniteDimensional ℂ T := by
    haveI := hS0.1
    let f : T →ₗ[ℂ] S0 := ((smD ε π).subtype.comp T.subtype).codRestrict S0 (fun x => x.2)
    refine Module.Finite.of_injective f (fun a b hab => ?_)
    have h : ((f a : S0) : H) = ((f b : S0) : H) := congrArg Subtype.val hab
    exact Subtype.ext (Subtype.ext h)
  have hTk : ∀ k ∈ Kset ε, ∀ y ∈ T, ∃ z ∈ T, (z : H) = π k (y : H) := by
    intro k hk y hy
    have hsy : IsSmoothVecU ε π (y : H) := (mem_smD_iff ε π _).1 y.2
    refine ⟨⟨π k y, (mem_smD_iff ε π _).2 (IsSmoothVecU.kStable hπ hk hsy)⟩, ?_, rfl⟩
    exact hS0.2.1 k hk _ hy
  have hTst : IsKStableSub ε (smE ε π) T := isKStableSub_of_kStable hπ hD T hTfd hTk
  have hwk' : IsKHWVec ε (smE ε π) (lowK ε lam) w := hwk
  let V := kLowSpan ε (smE ε π) w
  have hVT : V ≤ T := kLowSpan_le hTst hwS
  have hVfd : FiniteDimensional ℂ V := Submodule.finiteDimensional_of_le hVT
  have hVirr : IsKIrrHW ε (smE ε π) (lowK ε lam) V := kLowSpan_kIrrHW hGl hIU hwk' hw0 hVfd
  have hVst : IsKStableSub ε (smE ε π) V := kLowSpan_kStable hGl hwk'
  have hVk := kStable_of_isKStableSub hπ hD V hVfd hVst
  have hmapS : Submodule.map (smD ε π).subtype V = S0 := by
    have hle : Submodule.map (smD ε π).subtype V ≤ S0 := by
      rintro u ⟨y, hy, rfl⟩
      exact hVT hy
    rcases hS0.2.2.1 _ hle (by
        rintro g hg u ⟨y, hy, rfl⟩
        obtain ⟨z, hz, hze⟩ := hVk g hg y hy
        exact ⟨z, hz, hze⟩) with h | h
    · exfalso
      have hwm : (w : H) ∈ Submodule.map (smD ε π).subtype V := ⟨w, self_mem_kLowSpan w, rfl⟩
      rw [h] at hwm
      exact hw0 (Subtype.ext ((Submodule.mem_bot ℂ).1 hwm))
    · exact h
  rw [← hmapS] at hv
  obtain ⟨x0, hx0V, rfl⟩ := hv
  have hcV : ∀ y ∈ V, casimir (smE ε π) y = (casVal lam : ℂ) • y := by
    intro y _
    apply Subtype.ext
    rw [← casU_eq_casimir hD y]
    exact hcasS y ((mem_smD_iff ε π _).1 y.2)
  have hnB : (m:ℝ) ≤ 4 * B := le_four_mul hm hl hB
  refine ⟨?_, ?_⟩
  · intro g₀ hg₀
    obtain ⟨U, F, hUo, hgU, hF, hfe⟩ := ((mem_smD_iff ε π _).1 x0.2) g₀ hg₀
    exact ⟨U, F, hUo, hgU, hF, fun g hg hgi => hfe g hg hgi⟩
  intro S W hlen hX
  have hS0' : (0:ℝ) ≤ S := Nat.cast_nonneg _
  have hC0 : 0 ≤ 8 * Real.sqrt m * (B + S) :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (by linarith)
  have step : ∀ X, Formalism.REAL.hs X ≤ 1 → ∀ k ≤ S, ∀ z : smD ε π, z ∈ layer ε (smE ε π) V k →
      ‖actM (smE ε π) X z‖ ≤ 8 * Real.sqrt m * (B + S) * ‖z‖ := by
    intro X hXX k hk z hz
    have hlb := layer_bound hGl hIU hVirr hcV hm1 hB hnB hk hz
    exact norm_actM_le X hXX z (mul_nonneg hC0 (norm_nonneg _)) hlb
  have key : ∀ W' : List (Matrix (Fin m) (Fin m) ℂ), (∀ X ∈ W', Formalism.REAL.hs X ≤ 1) → ∀ (j : ℕ) (y : smD ε π),
      y ∈ layer ε (smE ε π) V j → j + W'.length ≤ S →
      ∃ z : smD ε π, z ∈ layer ε (smE ε π) V (j + W'.length) ∧
        (z : H) = PI.DSInfCharCap.dsigCW ε π W' y ∧ ‖z‖ ≤ (8 * Real.sqrt m * (B + S)) ^ W'.length * ‖y‖ := by
    intro W'
    induction W' with
    | nil =>
      intro _ j y hy _
      exact ⟨y, by simpa using hy, rfl, by simp⟩
    | cons X W' ih =>
      intro hXW j y hy hjl
      have hl' : j + W'.length ≤ S := by
        simp only [List.length_cons] at hjl
        omega
      obtain ⟨z, hz, hze, hzn⟩ := ih (fun Y hY => hXW Y (List.mem_cons_of_mem _ hY)) j y hy hl'
      have hXX : Formalism.REAL.hs X ≤ 1 := hXW X (List.mem_cons_self ..)
      refine ⟨actM (smE ε π) X z, ?_, ?_, ?_⟩
      · have hm' := actM_mem_layer hGl hVst X hz
        simpa [Nat.add_assoc] using hm'
      · show _ = PI.DSInfCharCap.dsigC ε π X (PI.DSInfCharCap.dsigCW ε π W' y)
        rw [← hze, dsigC_eq_actM hπ X z]
      · have h1 := step X hXX (j + W'.length) hl' z hz
        calc ‖actM (smE ε π) X z‖ ≤ 8 * Real.sqrt m * (B + S) * ‖z‖ := h1
          _ ≤ 8 * Real.sqrt m * (B + S) * ((8 * Real.sqrt m * (B + S)) ^ W'.length * ‖y‖) :=
            mul_le_mul_of_nonneg_left hzn hC0
          _ = (8 * Real.sqrt m * (B + S)) ^ (X :: W').length * ‖y‖ := by
            rw [List.length_cons, pow_succ]
            ring
  obtain ⟨z, _, hze, hzn⟩ := key W hX 0 x0 hx0V (by simpa using hlen)
  show ‖PI.DSInfCharCap.dsigCW ε π W (x0 : H)‖ ≤ (8 * Real.sqrt m * (B + S)) ^ W.length * ‖(x0 : H)‖
  rw [← hze]
  exact hzn
end CompanionTheory.Lime.T3
