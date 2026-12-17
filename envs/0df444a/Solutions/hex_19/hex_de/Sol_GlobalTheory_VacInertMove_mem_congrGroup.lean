-- Prove2me | solution 1 for GlobalTheory.VacInertMove.mem_congrGroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:21:11.055478+00:00
-- url     : https://prove2.me/submissions/588cdfc8-44e1-4a8b-ac45-43f4cd1c80a2

import Mathlib
import Definitions.hex_1e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormPeriodSq
import Definitions.hex_58.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroStandardThetaLineReadAdelic
import Definitions.hex_09.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergTranslateFixesThetaDeepLevel
import Definitions.hex_e8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicCharacterTrivialOfLocal
import Definitions.hex_4d.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsEtaTildeUnramified
import Definitions.hex_c4.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilOperatorLatticeStabiliserFixesVacuumNonsplit
import Definitions.hex_84.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumUnderAdelicPairUnitModulusFactor
import Definitions.hex_a4.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatticeOIffScaleMulFinitePartMemIdealLatticeStatement
import Definitions.hex_1e.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePartRationalTensorZeroAtPrimeIffPlaceIdemStatement
import Definitions.hex_28.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPrimeIffNonSplitPlaceIdempotentStatement
import Definitions.hex_5b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertIntegralPointsFixAdelicClassicalVacuum
import Theorems.hex_4e.hex_49.Thm_GlobalTheory_VacInertMove_finQ_mem_iff
import Theorems.hex_54.hex_78.Thm_GlobalTheory_VacInertMove_exists_prime_mem
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_1c.hex_d0.Thm_Formalism_FourierDecayAlt_P_A6x6_inv_mem
import Theorems.hex_d2.hex_bc.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_inv_mem
import Theorems.hex_15.hex_bf.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_gram
import Theorems.hex_56.hex_36.Thm_Formalism_FourierDecayAlt_P_CapelliTwoByTwo_gram
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_51.hex_a5.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_one
import Theorems.hex_a0.hex_c6.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_one
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_b1.hex_28.Thm_Formalism_FourierDecayAlt_P_NormBallVolumes_one_mem
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_dc.hex_c5.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_one
import Theorems.hex_4b.hex_cf.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_one
import Theorems.hex_52.hex_35.Thm_Formalism_GM_gammaIntegralityLemmas_IsIntP_one
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_f3.hex_58.Thm_Formalism_HC_D7_exists_prime_mem
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_68.hex_15.Thm_Formalism_L2_Col_CoordAt_sub_mem
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_68.hex_0d.Thm_Formalism_L2_Ker_IntOff_one
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_af.hex_9e.Thm_Formalism_LT_CoeffP_Bd_one
import Theorems.hex_0d.hex_df.Thm_Formalism_LT_TorsProof_one_mem
import Theorems.hex_68.hex_ce.Thm_Formalism_MainNotions_BridgeLemma_LocGen_one
import Theorems.hex_0b.hex_b9.Thm_Formalism_MainNotions_LemmaBAlt_HomD_one
import Theorems.hex_d5.hex_77.Thm_Formalism_MainNotions_PlaneGram_Slope_one
import Theorems.hex_b2.hex_9c.Thm_Formalism_MainNotions_TwGoodAll_one
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_b3.hex_40.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_one
import Theorems.hex_d8.hex_95.Thm_Formalism_PairingDivisionLocalBalance_GeV_one
import Theorems.hex_a9.hex_b5.Thm_GlobalTheory_AutomorphicL2Unitary_IsSubrep_inf
import Theorems.hex_63.hex_ca.Thm_GlobalTheory_HasUnitLeadingExpansion_one
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_InertParity_Ev_one
import Theorems.hex_11.hex_a7.Thm_GlobalTheory_InertParity_FiniteOrder_exists_prime_mem
import Theorems.hex_db.hex_2c.Thm_GlobalTheory_InertTrivial_exists_prime_mem
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_92.hex_a1.Thm_GlobalTheory_LevelTr_finQ_mt_inv_of_isFinPt
import Theorems.hex_9c.hex_65.Thm_GlobalTheory_LevelTr_finQ_mt_of_isFinPt
import Theorems.hex_e6.hex_cb.Thm_GlobalTheory_LevelTr_infPart_mt_of_mem_GfC
import Theorems.hex_a9.hex_71.Thm_GlobalTheory_NearerNeighbour_exists_prime_mem
import Theorems.hex_9f.hex_4b.Thm_GlobalTheory_Orb_IsGroupCoord_inv_mem
import Theorems.hex_be.hex_29.Thm_GlobalTheory_PairingLevels_Rep_one
import Theorems.hex_05.hex_56.Thm_GlobalTheory_SecRingIso_FnCorresp_one
import Theorems.hex_0a.hex_02.Thm_GlobalTheory_SepPoints_MeetsFibres_inf
import Theorems.hex_fc.hex_7e.Thm_GlobalTheory_Square_IsAwayUnit_one
import Theorems.hex_5a.hex_d1.Thm_GlobalTheory_T_finitePartRationalTensor_zeroAtPrime_iff_placeIdem
import Theorems.hex_ca.hex_69.Thm_GlobalTheory_T_inertPrime_iff_nonSplitPlaceIdempotent
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_81.hex_ad.Thm_GlobalTheory_UnrKill_exists_prime_mem
import Theorems.hex_2f.hex_b8.Thm_GlobalTheory_VecInv_Stab_one
import Theorems.hex_19.hex_32.Thm_PI_PolynomialProperness_GN_inv_mem
import Theorems.hex_24.hex_c2.Thm_PI_PolynomialProperness_GN_one_mem
import Theorems.hex_a3.hex_df.Thm_PI_TCS_Tr_inf
import Theorems.hex_39.hex_42.Thm_PI_TermsAtPtFiniteW_LeviW_gram
import Theorems.hex_68.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_zero_mem
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory IsDedekindDomain
open scoped Classical
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum
open Formalism.MainNotions.TaylorLogMetric (VC embT tor0 Hf lamOf area Th U)
open Formalism.MainNotions.StandardLatticesGL3 (WeilO HeckeU TT stdL pt oddE0)
open GlobalTheory.NormSum (Pair Tup minorPol ratG intG Cls gam)
open GlobalTheory.NormDict GlobalTheory.NormExact
open GlobalTheory.BotFormula (IsFinPt)
open GlobalTheory.IndefiniteRowSideFullHecke.ClassFunctionSumIntegral (IsDefiniteSpace IsOpenCompactLevel)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.VacInertMove
open GlobalTheory.WeilParts GlobalTheory.IdemSupport GlobalTheory.LocalGlobalChar Filter Topology
open GlobalTheory.BotClassDict (finQ)
open GlobalTheory.VacRead (lsB)
variable {D : D7}
namespace GlobalTheory.VacInertMove
theorem _root_.solution {V : HSp D} (hV : V.gram = 1) {g : GA D V} {x : Formalism.MainNotions.StandardLatticesGL3.GA D V.rank} (hg : IsFinPt V g x)
    (hs : Formalism.MainNotions.StandardLatticesGL3.SuppInert D (x : GL (Fin V.rank) (Formalism.MainNotions.StandardLatticesGL3.AE D)))
    (hi : Formalism.MainNotions.StandardLatticesGL3.IntG D (x : GL (Fin V.rank) (Formalism.MainNotions.StandardLatticesGL3.AE D))) : g ∈ congrGroup V (inertInt D) := by
  have e1 := GlobalTheory.LevelTr.finQ_mt_of_isFinPt V hV hg
  have e2 := GlobalTheory.LevelTr.finQ_mt_inv_of_isFinPt V hV hg
  have one : ∀ i j, finQ D ((1 : Matrix (Fin V.rank) (Fin V.rank) (AE D)) i j) =
      (1 : Matrix (Fin V.rank) (Fin V.rank) (Formalism.MainNotions.StandardLatticesGL3.AE D)) i j := fun i j => by
    rw [Matrix.one_apply, Matrix.one_apply]
    split_ifs
    · exact RingHom.map_one _
    · exact RingHom.map_zero _
  have oneI : ∀ i j, (1 : Matrix (Fin V.rank) (Fin V.rank) (Formalism.MainNotions.StandardLatticesGL3.AE D)) i j ∈ Formalism.MainNotions.StandardLatticesGL3.OhE D := fun i j => by
    rw [Matrix.one_apply]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  have inf : ∀ k ∈ GfC V, ∀ i j, infPart D ((mt V k - 1) i j) = 0 := fun k hk i j => by
    have h1 : (infPart D).mapMatrix (mt V k) = 1 := GlobalTheory.LevelTr.infPart_mt_of_mem_GfC V hk
    have h2 : (infPart D).mapMatrix (mt V k - 1) = 0 := by
      rw [RingHom.map_sub, h1, RingHom.map_one, sub_self]
    exact congrFun (congrFun h2 i) j
  have sp : ∀ v ε, IsPlaceIdem D v ε → ¬ NonSplitAt D v ε →
      g ∈ suppGroup V (1 - algebraMap (AF D.host.F) (AE D) ε) := fun v ε hε hn i j => by
    obtain ⟨q, hq, hqv⟩ := exists_prime_mem v
    have h1 := hs q hq (fun h => hn ((GlobalTheory.T.inertPrime_iff_nonSplitPlaceIdempotent D q hq v ε hε hqv).1 h)) i j
    rw [← e1, Matrix.map_apply, ← one, ← RingHom.map_sub, GlobalTheory.T.finitePartRationalTensor_zeroAtPrime_iff_placeIdem D q hq] at h1
    rw [sub_mul, one_mul, Matrix.sub_apply, h1 v ε hε hqv, sub_zero]
  have sp' : ∀ (k : GA D V) (a : AE D), k ∈ suppGroup V (1 - a) → ∀ i j, a * (mt V k - 1) i j = 0 := fun k a hk i j => by
    have := hk i j
    linear_combination -this
  intro i j
  refine ⟨⟨inf g hg.1 i j, ?_, fun v ε hε hn => sp' _ _ (sp v ε hε hn) i j⟩,
    ⟨inf _ (inv_mem hg.1) i j, ?_, fun v ε hε hn => sp' _ _ (inv_mem (sp v ε hε hn)) i j⟩⟩
  · rw [← finQ_mem_iff, Matrix.sub_apply, RingHom.map_sub, one]
    exact sub_mem (by have := (hi i j).1; rwa [← e1] at this) (oneI i j)
  · rw [← finQ_mem_iff, Matrix.sub_apply, RingHom.map_sub, one]
    exact sub_mem (by have := (hi i j).2; rwa [← e2] at this) (oneI i j)
end GlobalTheory.VacInertMove
