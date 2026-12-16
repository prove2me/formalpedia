-- Prove2me | solution 1 for GlobalTheory.QResChar.psiE_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T12:37:16.704819+00:00
-- url     : https://prove2.me/submissions/d0c1fd43-8dcc-437d-b1c8-8437e5b12542

import Mathlib
import Definitions.hex_df.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NabBaseChange
import Definitions.hex_18.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCompletedPairLatticeIffAdjointFrameMatrixInte
import Definitions.hex_24.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCompletedPairLatticeIffFrameMatrixIntegralOnH
import Definitions.hex_e4.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDualHalfLatticeDetectingCharacter
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_c6.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinPartMulIncAMem
import Definitions.hex_8d.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_InfPartOfSplitIdem
import Definitions.hex_d5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformizerSectionAtPrimeSet
import Theorems.hex_ad.hex_88.Thm_GlobalTheory_QResChar_psi_sympl
import Theorems.hex_58.hex_9b.Thm_GlobalTheory_QResChar_idemSum_single
import Theorems.hex_3e.hex_cf.Thm_GlobalTheory_QResChar_single_half
import Theorems.hex_bd.hex_6f.Thm_GlobalTheory_QResChar_not_mem_conj
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_ea.hex_4f.Thm_Formalism_FourierDecayAlt_P_B2x5_lift_add
import Theorems.hex_ee.hex_41.Thm_Formalism_FourierDecayAlt_P_B2x5_lift_zero
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_84.hex_8d.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_eq_lift_of_infPart
import Theorems.hex_75.hex_32.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_toEAf_liftE
import Theorems.hex_64.hex_a6.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_isIdemSum_conj
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_8b.hex_0d.Thm_Formalism_L2_Th1_A_CubeR_lift
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_1c.hex_d2.Thm_GlobalTheory_AdjVecLocal_frMapAdj_smul
import Theorems.hex_6b.hex_b8.Thm_GlobalTheory_ExportSeries_frMapAdj_smul
import Theorems.hex_fa.hex_fc.Thm_GlobalTheory_GLq_LabelModel_lift
import Theorems.hex_58.hex_94.Thm_GlobalTheory_HalfDuality_trace_mul_single
import Theorems.hex_b3.hex_14.Thm_GlobalTheory_HalfLatInt_isIntM_adj
import Theorems.hex_60.hex_d5.Thm_GlobalTheory_HalfLatInt_isIntM_of_mem
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_df.hex_15.Thm_GlobalTheory_KS_InvHom_inv_one
import Theorems.hex_65.hex_4c.Thm_GlobalTheory_LatVac_mem_of_char
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_e6.hex_1a.Thm_GlobalTheory_OrientedHeis_symplO_skew
import Theorems.hex_58.hex_fc.Thm_GlobalTheory_PlaceModelSum_idem_smul_latO
import Theorems.hex_60.hex_d2.Thm_GlobalTheory_PlaceModel_symplO_skew
import Theorems.hex_0f.hex_9c.Thm_GlobalTheory_PlaceVec_finPart_mem_intAE
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_2b.hex_19.Thm_GlobalTheory_SignedHC_InCoset_lift
import Theorems.hex_cb.hex_a5.Thm_GlobalTheory_SplitDualElt_lift_add
import Theorems.hex_6e.hex_ec.Thm_GlobalTheory_SplitScalar_symplO_skew
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_73.hex_af.Thm_GlobalTheory_TorsionSections_SecCond_push
import Theorems.hex_cc.hex_69.Thm_GlobalTheory_Tow_LatHalf_isIntM_adj
import Theorems.hex_ad.hex_be.Thm_GlobalTheory_Tow_LatHalf_isIntM_of_mem
import Theorems.hex_a3.hex_3e.Thm_GlobalTheory_WeilVacMove_symplO_skew
import Theorems.hex_78.hex_c8.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_lift_zero
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR
open Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open GlobalTheory.ConjTwist GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.OnTies GlobalTheory.OnCmp GlobalTheory.BaseCmp
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Classical
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
noncomputable section
open GlobalTheory GlobalTheory.QResChar
open Formalism.IndefR.Fin.LevelGroupLemmas.Lat (liftE lift lift_add lift_zero toEAf_liftE eq_lift_of_infPart)
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S : HSp D} {Λ : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)}
  {β : GL (Fin S.rank) (EAf D)} {PP : Pl D.host.E} {e : AE D}
namespace GlobalTheory.QResChar
theorem _root_.solution (hψ : IsStdChar D ψ (-1)) (hS : IsSelfDualC S Λ) (fS : Formalism.L2.DIV.IsFrame β Λ) (a : Fin S.rank)
    (he : Formalism.L2.NTheta.IsIdemAt e PP)
    (hP : ((D.host.QS * D.host.q * Ideal.absNorm D.host.ccK : ℕ) : 𝓞 D.host.E) ∉ PP.asIdeal)
    {ϖ : 𝓞 D.host.E} (h0 : ϖ ≠ 0) (hϖ : ϖ ∈ PP.asIdeal) :
    ∃ w ∈ Formalism.L2.Herm.intAf D.host.F D.host.E, psiE ψ (eToEAf D (ϖ : D.host.E)⁻¹ * toEAf D e * w) ≠ 1 := by
  by_contra hn
  push Not at hn
  have hee : toEAf D e * toEAf D e = toEAf D e := by rw [← map_mul, he.1.1]
  have hm : toEAf D e * (eToEAf D (ϖ : D.host.E)⁻¹ * toEAf D e) = eToEAf D (ϖ : D.host.E)⁻¹ * toEAf D e := by
    rw [mul_left_comm, hee]
  obtain ⟨y, hyh, hy0, hy⟩ := single_half (β := β) he a hm
  have hP1 : ∀ P ∈ ({PP} : Finset (Pl D.host.E)),
      ((D.host.QS * D.host.q * Ideal.absNorm D.host.ccK : ℕ) : 𝓞 D.host.E) ∉ P.asIdeal := fun P h => by
    rw [Finset.mem_singleton.1 h]; exact hP
  have hyL := GlobalTheory.LatVac.mem_of_char hψ hS hS (u := y) (Matrix.ext hy0) fun u hu => by
    have hu' := GlobalTheory.PlaceModelSum.idem_smul_latO (e := cA D e) (by rw [← map_mul, he.1.1]) hu
    have hint : IsIntM (frMapAdj S S β β (cA D e • u)) :=
      GlobalTheory.HalfLatInt.isIntM_adj hS hS fS fS (GlobalTheory.HalfLatInt.isIntM_of_mem hS fS fS
        (Formalism.IndefR.Fin.LevelGroupLemmas.isIdemSum_conj (idemSum_single he)) (not_mem_conj hP) (fun i j => by
          rw [Matrix.smul_apply, smul_eq_mul, ← mul_assoc, ← map_mul, he.1.1]) hu')
    have h1 := hn _ (hint a a)
    rw [GlobalTheory.AdjVecLocal.frMapAdj_smul, Matrix.smul_apply, smul_eq_mul] at h1
    have h3 : ∀ x p : EAf D, x * (p * toEAf D e) = p * toEAf D e * (toEAf D e * x) := fun x p => by
      linear_combination (-(x * p)) * hee
    rw [GlobalTheory.OrientedHeis.symplO_skew u y, AddChar.map_neg_eq_inv, psi_sympl ψ S S β β u y hy0, hy,
      GlobalTheory.HalfDuality.trace_mul_single, h3, h1, inv_one]
  have h2 := GlobalTheory.HalfLatInt.isIntM_of_mem hS fS fS (idemSum_single he) hP1 hyh hyL a a
  rw [hy, Matrix.single_apply_same] at h2
  refine (he.2 ϖ h0).1 hϖ (GlobalTheory.PlaceVec.finPart_mem_intAE ?_)
  rw [map_mul, mul_comm]
  exact h2
end GlobalTheory.QResChar
