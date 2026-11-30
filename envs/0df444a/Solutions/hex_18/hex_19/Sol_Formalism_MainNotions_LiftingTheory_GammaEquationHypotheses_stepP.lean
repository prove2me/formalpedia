-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.GammaEquationHypotheses.stepP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:34:35.936073+00:00
-- url     : https://prove2.me/submissions/402b2c5d-629b-40b4-bee5-182803ac43fc

import Mathlib
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_12.hex_3e.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCLower
import Definitions.hex_b1.hex_d1.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharp
import Definitions.hex_bf.hex_ea.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddUnitInvHolds
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG
import Definitions.hex_3b.hex_37.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddG
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_f0.hex_b8.Def_Formalism_GaussValuationBounds_GaussValueContraction_ScaledPowMemSpanCeil
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Theorems.hex_e3.hex_75.Thm_P2M_Formalism_MainNotions_LiftingTheory_h3__smul_247d3f6ddd16
import Theorems.hex_ec.hex_a7.Thm_P2M_Formalism_MainNotions_LiftingTheory_h3__zero_1d62a8075150
import Theorems.hex_b1.hex_2d.Thm_Formalism_MainNotions_LiftingTheory_GammaEquationHypotheses_p_ne
import Theorems.hex_b4.hex_ec.Thm_Formalism_MainNotions_LiftingTheory_GammaEquationHypotheses_g_N
import Theorems.hex_e0.hex_f3.Thm_Formalism_MainNotions_LiftingTheory_GammaEquationHypotheses_tors
import Theorems.hex_d3.hex_13.Thm_Formalism_MainNotions_LiftingTheory_GammaEquationHypotheses_step
import Theorems.hex_40.hex_cc.Thm_Formalism_MainNotions_LiftingTheory_GammaEquationHypotheses_clear
import Theorems.hex_72.hex_b8.Thm_Formalism_MainNotions_LiftingTheory_GammaEquationHypotheses_reps
import Theorems.hex_2a.hex_b5.Thm_Formalism_MainNotions_LiftingTheory_GammaEquationHypotheses_sum_N
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_33.hex_db.Thm_Formalism_WachCohomologyFacts_LaurentOrder_inj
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
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Finset
variable {O A LL D : Type} [CommRing O] [CommRing A] [Algebra O A] [Field LL] [Algebra O LL]
  [AddCommGroup D] [Module O D] [Module A D] [IsScalarTower O A D]
variable {v : AddValuation LL (WithTop ℚ)} {p : ℕ} {P : A} {U : O} {g : D →ₗ[O] D}
  {N : Submodule O D} {d : ℕ} {b : Fin d → D}
open Formalism.MainNotions.LiftingTheory.GammaEquationHypotheses
variable (H : GammaEquationHypotheses v p P U g N b)
include H
namespace Formalism.MainNotions.LiftingTheory.GammaEquationHypotheses
theorem _root_.solution (z : D) (hz : z ∈ N) (R : ℕ) (hR : 1 ≤ R) (c : ℕ → Fin d → LL)
    (hP : h3P LL p P g N b z c R) : ∃ e, h3P LL p P g N b z (Function.update c R e) (R + 1) := by
  obtain ⟨k₀, hk₀⟩ := H.clear (range R ×ˢ (univ : Finset (Fin d))) (fun i => c i.1 i.2)
  obtain ⟨y₀, hy₀⟩ := H.reps R k₀ c
    (fun r hr m => hk₀ (r, m) (by simp [hr]) k₀ le_rfl)
  obtain ⟨xR, hxR, E0⟩ := hP k₀ y₀ hy₀
  obtain ⟨ξ, x', hx', hdec⟩ := H.dec xR hxR
  rw [hdec] at E0
  have ha : algebraMap O LL (U ^ R - 1) ≠ 0 := by
    intro h0
    have := H.val R hR
    rw [h0, AddValuation.map_zero] at this
    exact absurd this.symm (WithTop.natCast_ne_top _)
  have hp0 : ((p : ℕ) : LL) ≠ 0 := H.p_ne
  refine ⟨fun m => -(algebraMap O LL (ξ m)) / (algebraMap O LL (U ^ R - 1) * ((p : ℕ) : LL) ^ k₀), ?_⟩
  intro k y hy
  have hyr : ∀ r < R, ((p : ℕ) : O) ^ k₀ • y r = ((p : ℕ) : O) ^ k • y₀ r := by
    intro r hr
    funext m
    apply H.inj
    have h1 := hy r (by omega) m
    rw [Function.update_of_ne (by omega)] at h1
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_pow, map_natCast]
    rw [h1, hy₀ r hr m]
    ring
  have hW : ((p : ℕ) : O) ^ k₀ • (∑ r ∈ range R, P ^ r • h3β b (y r)) =
      ((p : ℕ) : O) ^ k • (∑ r ∈ range R, P ^ r • h3β b (y₀ r)) := by
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [smul_comm _ (P ^ r), ← h3β_smul, hyr r (Finset.mem_range.1 hr), h3β_smul, smul_comm _ (P ^ r)]
  obtain ⟨x'', hx'', E2⟩ := H.step R k₀ k _ z ξ (((p : ℕ) : O) ^ k₀ • y R) x' hx' E0
  have hη : ((p : ℕ) : O) ^ k • ξ + (U ^ R - 1) • (((p : ℕ) : O) ^ k₀ • y R) = 0 := by
    funext m
    apply H.inj
    have h1 := hy R (by omega) m
    rw [Function.update_self] at h1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, map_pow, map_natCast,
      Pi.zero_apply]
    rw [h1, map_zero]
    field_simp
    ring
  rw [hη, h3β_zero, smul_zero, zero_add] at E2
  have hWN := H.sum_N (R + 1) y
  apply H.tors (R + 1) k₀ _ (N.sub_mem (N.sub_mem (H.g_N _ hWN) hWN) (N.smul_mem _ hz))
  refine ⟨x'', hx'', ?_⟩
  rw [← E2, smul_sub, smul_sub, ← map_smul, Finset.sum_range_succ, smul_add, hW, smul_comm _ (P ^ R),
    ← h3β_smul, smul_smul, ← pow_add]
end Formalism.MainNotions.LiftingTheory.GammaEquationHypotheses
