-- Prove2me | solution 1 for GlobalTheory.QResChar.psiE_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T12:37:11.79056+00:00
-- url     : https://prove2.me/submissions/6bd0b7b9-13cf-42d3-b754-c4126df8584d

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
import Theorems.hex_83.hex_64.Thm_GlobalTheory_QResChar_frMapAdj_one
import Theorems.hex_3e.hex_cf.Thm_GlobalTheory_QResChar_single_half
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_ea.hex_4f.Thm_Formalism_FourierDecayAlt_P_B2x5_lift_add
import Theorems.hex_ee.hex_41.Thm_Formalism_FourierDecayAlt_P_B2x5_lift_zero
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b1.hex_28.Thm_Formalism_FourierDecayAlt_P_NormBallVolumes_one_mem
import Theorems.hex_3b.hex_81.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul_mem
import Theorems.hex_40.hex_31.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul_mem
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_84.hex_8d.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_eq_lift_of_infPart
import Theorems.hex_75.hex_32.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_toEAf_liftE
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_8b.hex_0d.Thm_Formalism_L2_Th1_A_CubeR_lift
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_0d.hex_df.Thm_Formalism_LT_TorsProof_one_mem
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_1c.hex_d2.Thm_GlobalTheory_AdjVecLocal_frMapAdj_smul
import Theorems.hex_5d.hex_01.Thm_GlobalTheory_DatumFourier_mem_latO_of_int
import Theorems.hex_b2.hex_a2.Thm_GlobalTheory_Dict_DualMark_mem_of_dvd
import Theorems.hex_6b.hex_b8.Thm_GlobalTheory_ExportSeries_frMapAdj_smul
import Theorems.hex_fa.hex_fc.Thm_GlobalTheory_GLq_LabelModel_lift
import Theorems.hex_31.hex_5c.Thm_GlobalTheory_HalfCompare_mem_of_dvd
import Theorems.hex_58.hex_94.Thm_GlobalTheory_HalfDuality_trace_mul_single
import Theorems.hex_d5.hex_72.Thm_GlobalTheory_HalfLatInt_mem_of_isIntM
import Theorems.hex_19.hex_77.Thm_GlobalTheory_IdemRes_resS_idem_eq_one
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_29.hex_54.Thm_GlobalTheory_LatVac_char_sympl_eq_one
import Theorems.hex_74.hex_4a.Thm_GlobalTheory_LevelPairing_mem_of_dvd
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_86.hex_d3.Thm_GlobalTheory_SW_HAct_mul_mem
import Theorems.hex_68.hex_62.Thm_GlobalTheory_SeriesTie_IsRatScalar_intro
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_2b.hex_19.Thm_GlobalTheory_SignedHC_InCoset_lift
import Theorems.hex_cb.hex_a5.Thm_GlobalTheory_SplitDualElt_lift_add
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_98.hex_66.Thm_PI_PolynomialProperness_GN_mul_mem
import Theorems.hex_24.hex_c2.Thm_PI_PolynomialProperness_GN_one_mem
import Theorems.hex_78.hex_c8.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_lift_zero
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_68.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_zero_mem
import Theorems.hex_b2.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfModelLatA_normCc_mem_AA
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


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
    {m : EAf D} (hm : toEAf D e * m = m) (hi : m ∈ Formalism.L2.Herm.intAf D.host.F D.host.E) : psiE ψ m = 1 := by
  obtain ⟨y, hyh, hy0, hy⟩ := single_half (β := β) he a hm
  have hP1 : ∀ P ∈ ({PP} : Finset (Pl D.host.E)),
      ((D.host.QS * D.host.q * Ideal.absNorm D.host.ccK : ℕ) : 𝓞 D.host.E) ∉ P.asIdeal := fun P h => by
    rw [Finset.mem_singleton.1 h]; exact hP
  have hyL := GlobalTheory.HalfLatInt.mem_of_isIntM hS hS fS fS (idemSum_single he) hP1 hyh (by
    rw [hy]
    intro i j
    rw [Matrix.single_apply]
    split_ifs
    exacts [hi, zero_mem _])
  have ht : frMapAdj S S β β (cA D e • (1 : WO S S)) = toEAf D e • (1 : Matrix (Fin S.rank) (Fin S.rank) (EAf D)) := by
    rw [GlobalTheory.AdjVecLocal.frMapAdj_smul, frMapAdj_one]
  have hN : Ideal.absNorm D.host.ccK ≠ 0 := fun h0 => D.host.ccK_ne_bot (Ideal.absNorm_eq_zero_iff.1 h0)
  have htL := GlobalTheory.DatumFourier.mem_latO_of_int hS hS fS fS (idemSum_single he) hN
    (ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA.normCc_mem_AA D)
    (fun P h hm => hP1 P h (GlobalTheory.HalfCompare.mem_of_dvd hm (Dvd.intro_left _ rfl)))
    (x := cA D e • (1 : WO S S)) (fun i j => by
      rw [Matrix.smul_apply, smul_eq_mul, ← mul_assoc, ← map_mul, he.1.1]) (by
      rw [ht]
      intro i j
      rw [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
      refine mul_mem (GlobalTheory.IdemRes.resS_idem_eq_one D _ _ he).1 ?_
      split_ifs
      exacts [one_mem _, zero_mem _])
  have h := GlobalTheory.LatVac.char_sympl_eq_one hψ hS hS htL hyL
  rwa [psi_sympl ψ S S β β _ y hy0, hy, GlobalTheory.HalfDuality.trace_mul_single, ht, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one, hm] at h
end GlobalTheory.QResChar
