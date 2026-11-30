-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.Relay2.formal_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:39:33.544699+00:00
-- url     : https://prove2.me/submissions/3081cbb3-c6bd-43e6-8e57-bd416dce19f2

import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Theorems.hex_06.hex_e6.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InN_i_smul_a2c92e7149f4
import Theorems.hex_4f.hex_df.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InN_i_add_26f296f5cf97
import Theorems.hex_88.hex_14.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InN_i_osmul_9c52eff98009
import Theorems.hex_ef.hex_18.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_lsmul_eq
import Theorems.hex_32.hex_53.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2___lsmul_4ceb4910f2ae
import Theorems.hex_36.hex_16.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_principal_unit_pow_sub_one_dvd
import Theorems.hex_d0.hex_00.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_alg_step
import Theorems.hex_a7.hex_c9.Thm_Formalism_CL_CSharpG_key
import Theorems.hex_8e.hex_24.Thm_Formalism_CL_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_dc.hex_53.Thm_P2M_Formalism_MainNotions_LiftingTheory_frame____inj_0c2a73cb35af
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
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_cuts
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_ell
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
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
open Classical
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.Relay2
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.UnusedSlot80.Relay2
theorem _root_.solution (T : LocLat G Qp LL O) (c : ZMod n)
    (hinj : Function.Injective (algebraMap O LL))
    (hO2 : ∀ x : LL, 0 ≤ v x → ∃ o : O, algebraMap O LL o = x) (hπ : W.π₀ ∈ W.AΔ)
    (hw : ∃ w : (LetA O n)ˣ, W.π₀ = (w : LetA O n) * letπ ^ (PD.p - 1))
    (h1 : ∀ (r : ℕ) (x : W.DD T), Formalism.MainNotions.LiftingTheory.InNΔi W T c x → ∃ x', Formalism.MainNotions.LiftingTheory.InNΔi W T c x' ∧
      W.γ T (W.π₀ ^ r • x) - W.π₀ ^ r • x = (Formalism.MainNotions.LiftingTheory.u₁ W ^ r - 1) • (W.π₀ ^ r • x) +
        W.π₀ ^ (r + 1) • x')
    (h2 : ∀ r : ℕ, 1 ≤ r →
      v (algebraMap O LL (Formalism.MainNotions.LiftingTheory.u₁ W ^ r - 1)) = ((1 + padicValNat PD.p r : ℕ) : WithTop ℚ))
    (R : ℕ) (E : W.DD T) (hE : ∃ E', Formalism.MainNotions.LiftingTheory.InNΔi W T c E' ∧ E = W.π₀ • E')
    (hγ : ∃ z, Formalism.MainNotions.LiftingTheory.InNΔi W T c z ∧ W.γ T E - E = W.π₀ ^ R • z) :
    ∃ (k : ℕ) (x : W.DD T), Formalism.MainNotions.LiftingTheory.InNΔi W T c x ∧ Formalism.MainNotions.ArcLiftingSetup.lA W ^ k • E = W.π₀ ^ R • x := by
  obtain ⟨z, hz, hzE⟩ := hγ
  have key : ∀ r, 1 ≤ r → r ≤ R → ∃ (k : ℕ) (x : W.DD T), Formalism.MainNotions.LiftingTheory.InNΔi W T c x ∧
      Formalism.MainNotions.ArcLiftingSetup.lA W ^ k • E = W.π₀ ^ r • x := by
    intro r hr1
    induction r with
    | zero => omega
    | succ r ih =>
      intro hrR
      rcases Nat.eq_zero_or_pos r with h0 | hpos
      · subst h0; obtain ⟨E', hE', rfl⟩ := hE; exact ⟨0, E', hE', by simp⟩
      obtain ⟨k, x, hx, hkx⟩ := ih hpos (by omega)
      obtain ⟨x', hx', h1x⟩ := h1 r x hx
      obtain ⟨e, he⟩ := principal_unit_pow_sub_one_dvd W hinj hO2 r (h2 r hpos)
      set a : LetA O n := algebraMap O (LetA O n) (Formalism.MainNotions.LiftingTheory.u₁ W ^ r - 1) with ha
      have e1 : W.γ T (W.π₀ ^ r • x) - W.π₀ ^ r • x = Formalism.MainNotions.ArcLiftingSetup.lA W ^ k • (W.π₀ ^ R • z) := by
        rw [← hkx, γ_lsmul, ← smul_sub, hzE]
      rw [← algebraMap_smul (LetA O n) (Formalism.MainNotions.LiftingTheory.u₁ W ^ r - 1), ← ha, e1] at h1x
      have hR : W.π₀ ^ R = W.π₀ ^ r * W.π₀ * W.π₀ ^ (R - (r + 1)) := by
        rw [← pow_succ, ← pow_add]; congr 1; omega
      set y := W.π₀ ^ (R - (r + 1)) • (Formalism.MainNotions.ArcLiftingSetup.lA W ^ k • z) - x' with hy
      have h3 : W.π₀ ^ r • (a • x - W.π₀ • y) = 0 := by
        rw [hR] at h1x
        rw [hy]
        exact alg_step _ _ _ _ _ _ _ _ _ h1x rfl
      have h4 := Formalism.MainNotions.LiftingTheory.frame_π₀_inj W T hw r _ h3
      rw [sub_eq_zero] at h4
      have hyN : Formalism.MainNotions.LiftingTheory.InNΔi W T c y := by
        rw [hy, sub_eq_add_neg, ← neg_one_smul O x', ← lsmul_eq]
        exact InNΔi_add W T c (InNΔi_smul W T c (W.AΔ.pow_mem hπ _) (InNΔi_osmul W T c _ hz))
          (InNΔi_osmul W T c _ hx')
      refine ⟨k + (1 + padicValNat PD.p r), e • y, InNΔi_osmul W T c e hyN, ?_⟩
      rw [pow_add, mul_smul, smul_comm, hkx, ← lsmul_eq, smul_comm, ← he, mul_smul,
        ← algebraMap_smul (LetA O n) (Formalism.MainNotions.LiftingTheory.u₁ W ^ r - 1) x, ← ha, h4, smul_comm e, pow_succ,
        mul_smul]
  rcases Nat.eq_zero_or_pos R with h0 | hpos
  · subst h0
    obtain ⟨E', hE', rfl⟩ := hE
    exact ⟨0, W.π₀ • E', InNΔi_smul W T c hπ hE', by simp⟩
  · exact key R hpos le_rfl
end Formalism.MainNotions.UnusedSlot80.Relay2
