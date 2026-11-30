-- Prove2me | Definitions.hex_81.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StandardOrbitSeriesValuationBoundZero
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_StandardOrbitSeriesValuationBoundZero
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T19:23:25.503444+00:00
-- url     : https://prove2.me/theorems/810e5783-e1ed-5d93-817d-e259bcd71412
-- title:
--   Standard Orbit Series Valuation Bound Zero
-- statement:
--   Definitions and structural lemmas for Standard Orbit Series Valuation Bound Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/StandardOrbitSeriesValuationBoundZero.lean

import Mathlib
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_82.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BeData
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_e5.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementB
import Definitions.hex_4c.hex_7f.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_HurwitzSubstituteTwoSeries
import Definitions.hex_0b.hex_9b.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_OfClosedInt
import Definitions.hex_c7.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegralOrbitSeriesStatement
import Definitions.hex_e8.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AddCoordExponentIntegralJetsUnramifiedStatement
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_2d.hex_6f.Thm_Formalism_FG_FormalGroupCoefficients_cc_subst
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_20.hex_65.Thm_Formalism_L2_KerInert_Jet_cc_subst
import Theorems.hex_cc.hex_62.Thm_Formalism_L2_KerInert_Jet_fc_of_subset
import Theorems.hex_46.hex_a4.Thm_Formalism_L2_KerInert_Jet_hur_C
import Theorems.hex_50.hex_99.Thm_Formalism_L2_KerInert_Jet_hur_X
import Theorems.hex_aa.hex_4d.Thm_Formalism_L2_KerInert_Jet_hur_mul
import Theorems.hex_b7.hex_37.Thm_Formalism_L2_KerInert_Jet_hur_neg
import Theorems.hex_4d.hex_65.Thm_Formalism_L2_KerInert_Jet_hur_of_int
import Theorems.hex_cd.hex_2d.Thm_Formalism_L2_KerInert_Jet_hur_subst
import Theorems.hex_a0.hex_10.Thm_Formalism_L2_KerInert_Jet_hur_substInv
import Theorems.hex_7b.hex_16.Thm_Formalism_L2_KerInert_Jet_hur_sum
import Theorems.hex_3d.hex_f8.Thm_Formalism_L2_KerInert_Jet_hur_zero
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_c4.hex_c2.Thm_Formalism_L2_Th1_A_Q1_cc_subst
import Theorems.hex_d0.hex_4a.Thm_Formalism_L2_Th1_A_ZSer_cc_subst
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_1a.hex_ed.Thm_Formalism_L2_Th1_C_JetSubstitutionLemmas_cc_subst
import Theorems.hex_c3.hex_7e.Thm_Formalism_L2_Th1_C_USideB_cc_subst
import Theorems.hex_49.hex_3d.Thm_Formalism_L2_Th1_E_TransW_Sim_trans
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd Classical
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D (F1 F2 OwOK TrDual addC thetaInZ sumE expF xOfZ)
open Formalism.InvariantFactorPaths.G7 (UnrOK IsLawOfLog cob lgF at1)
open Formalism.L2.KerInert.Jet (Hur fc fc_of_subset hur_subst hur_mul hur_sum hur_zero hur_neg hur_C hur_X hur_of_int hur_substInv cc_subst)
namespace GlobalTheory.KerZero
def ball (K : Type) [NormedField K] [IsUltrametricDist K] : Subring K where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' := fun {a b} ha hb => by
    simp only [Set.mem_setOf_eq] at *
    rw [norm_mul]
    exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' := fun {a b} ha hb => (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' := fun {a} ha => by simpa using ha
section Gen
variable {K : Type} [Field K] [CharZero K] (R : Subring K)
end Gen
section Cp
variable {l : ℕ} [Fact l.Prime]
variable {d N0 N1 : ℕ} [NeZero d]
def uL (σ : MaximalUnramifiedExtension l →+* MaximalUnramifiedExtension l) (c : MaximalUnramifiedExtension l) (a : Fin N0) (b : Fin N1) : MvPowerSeries (ZMod d × Fin N0 × Fin N1) ℂ_[l] :=
  ∑ s : ZMod d, if s.val % 2 = 0 then
    MvPowerSeries.C ((MaximalUnramifiedExtension l).subtype (σ^[s.val] c)) * (MvPowerSeries.X (s, a, b) : MvPowerSeries (ZMod d × Fin N0 × Fin N1) ℂ_[l]) else 0
def vL (σ : MaximalUnramifiedExtension l →+* MaximalUnramifiedExtension l) (c : MaximalUnramifiedExtension l) (a : Fin N0) (b : Fin N1) : MvPowerSeries (ZMod d × Fin N0 × Fin N1) ℂ_[l] :=
  ∑ s : ZMod d, if s.val % 2 = 0 then 0 else
    MvPowerSeries.C ((MaximalUnramifiedExtension l).subtype (σ^[s.val] c)) * (MvPowerSeries.X (s, a, b) : MvPowerSeries (ZMod d × Fin N0 × Fin N1) ℂ_[l])
variable {ι : Type}
end Cp
section Main
variable {l : ℕ} [Fact l.Prime] {d N0 N1 : ℕ} [NeZero d] {ι : Type} [Fintype ι]
end Main
end GlobalTheory.KerZero


