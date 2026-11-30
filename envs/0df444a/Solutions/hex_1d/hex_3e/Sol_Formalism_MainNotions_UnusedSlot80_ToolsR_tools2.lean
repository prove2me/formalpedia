-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.ToolsR.tools2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:02:11.213877+00:00
-- url     : https://prove2.me/submissions/4d4b03f9-7bde-4d54-919c-e0607cb81a12

import Mathlib
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_b3.hex_fb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingConditionOfDeltaInvariants
import Definitions.hex_5f.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorGeneralOfRingCondition
import Definitions.hex_a3.hex_dc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmasUnramifiedOfRingCondition
import Theorems.hex_2f.hex_47.Thm_Formalism_MainNotions_UnusedSlot80_ToolsR_weierP
import Theorems.hex_ec.hex_3a.Thm_Formalism_MainNotions_UnusedSlot80_ToolsR_pS_sub
import Theorems.hex_75.hex_ac.Thm_P2M_Formalism_MainNotions_UnusedSlot80_ToolsR_____cc_4ec2a86900b2
import Theorems.hex_28.hex_ed.Thm_P2M_Formalism_MainNotions_UnusedSlot80_ToolsR_cancel_A__d7c9d5354d52
import Theorems.hex_8c.hex_1c.Thm_P2M_Formalism_MainNotions_UnusedSlot80_ToolsR__pow_A__581aa4b9031b
import Theorems.hex_f6.hex_82.Thm_P2M_Formalism_MainNotions_UnusedSlot80_ToolsR_qP_A__01e9dc1c5a58
import Theorems.hex_4b.hex_0e.Thm_Formalism_MainNotions_UnusedSlot80_ToolsR_modp
import Theorems.hex_3e.hex_65.Thm_Formalism_MainNotions_UnusedSlot80_ToolsR_pS_const
import Theorems.hex_be.hex_95.Thm_Formalism_MainNotions_UnusedSlot80_ToolsR_cc_subst
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.ToolsR
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ} {W : LocWach PD LL O v n}
open Formalism.MainNotions.WachCoordinates
variable [IsDomain O]
namespace Formalism.MainNotions.UnusedSlot80.ToolsR
theorem _root_.solution (hR : RingP W) (hp0 : ((PD.p : ℕ) : O) ≠ 0)
    [IsAdicComplete (Ideal.span {((PD.p : ℕ) : O)}) O] (hpu : ¬ IsUnit ((PD.p : ℕ) : O)) (s : ℕ) :
    ∃ (u : LetA O n) (P : Polynomial O), IsUnit u ∧ P.Monic ∧ P.natDegree = PD.p ^ s ∧
      (∀ k < PD.p ^ s, ((PD.p : ℕ) : O) ∣ P.coeff k) ∧ pS W s = u * Polynomial.aeval W.π₀ P := by
  set pA : LetA O n := ((PD.p : ℕ) : LetA O n) with hpA
  obtain ⟨v, hvΔ, hvu, r, hr⟩ := modp hR hp0 s
  have hpS : pS W s = v * W.π₀ ^ (PD.p ^ s) + pA * (r + 1) := by
    have := pS_sub (W := W) s
    rw [hr] at this
    linear_combination this
  have hpSΔ : pS W s ∈ W.AΔ := φpow_AΔ s (qP_AΔ hR)
  have hpΔ : pA ∈ W.AΔ := Subalgebra.natCast_mem _ _
  have hr1 : r + 1 ∈ W.AΔ := by
    refine cancel_AΔ hpΔ (fun i => ?_) ?_
    · simp only [hpA, Pi.natCast_apply]
      exact_mod_cast (by
        intro h
        have := congrArg constantCoeff h
        simp only [map_natCast, map_zero] at this
        exact hp0 this : ((PD.p : ℕ) : PowerSeries O) ≠ 0)
    · have : pA * (r + 1) = pS W s - v * W.π₀ ^ (PD.p ^ s) := by rw [hpS]; ring
      rw [this]
      exact W.AΔ.sub_mem hpSΔ (W.AΔ.mul_mem hvΔ (W.AΔ.pow_mem hR.1 _))
  obtain ⟨g, hg, -⟩ := hR.2.1 v hvΔ
  obtain ⟨h, hh, -⟩ := hR.2.1 (r + 1) hr1
  have ha0 : constantCoeff (W.π₀ 0) = 0 := π₀₁_cc hR
  have hs0 := HasSubst.of_constantCoeff_zero' ha0
  have hgu : IsUnit (constantCoeff (g 0)) := by
    have hv0 : IsUnit (v 0) := hvu.map (Pi.evalRingHom (fun _ : ZMod n => PowerSeries O) 0)
    rw [hg 0] at hv0
    have := hv0.map constantCoeff
    rwa [cc_subst ha0] at this
  obtain ⟨P, u0, hu0, hPm, hPd, hPc, hF⟩ :=
    weierP ((PD.p : ℕ) : O) hpu (PD.p ^ s) (g 0) (h 0) hgu
  refine ⟨fun _ => subst (W.π₀ 0) u0, P, ?_, hPm, hPd, hPc, ?_⟩
  · rw [Pi.isUnit_iff]
    intro i
    rw [← coe_substAlgHom hs0]
    exact hu0.map _
  · obtain ⟨c, hc⟩ := pS_const (W := W) s
    have h0 : pS W s 0 = subst (W.π₀ 0) ((P : PowerSeries O) * u0) := by
      rw [← hF, ← coe_substAlgHom hs0]
      have e : pS W s 0 = v 0 * W.π₀ 0 ^ (PD.p ^ s) + ((PD.p : ℕ) : PowerSeries O) * (r + 1) 0 := by
        rw [hpS]; rfl
      rw [e, hg 0, hh 0, ← coe_substAlgHom hs0]
      simp [map_add, map_mul, map_pow, substAlgHom_X, map_natCast]
    funext i
    have e1 : pS W s i = pS W s 0 := by rw [hc]
    have e2 : (Polynomial.aeval W.π₀ P) i = Polynomial.aeval (W.π₀ 0) P := by
      exact (Polynomial.aeval_algHom_apply (Pi.evalAlgHom O (fun _ : ZMod n => PowerSeries O) i) W.π₀ P).symm
    rw [Pi.mul_apply, e1, e2, h0, subst_mul hs0, subst_coe hs0, mul_comm]
end Formalism.MainNotions.UnusedSlot80.ToolsR
