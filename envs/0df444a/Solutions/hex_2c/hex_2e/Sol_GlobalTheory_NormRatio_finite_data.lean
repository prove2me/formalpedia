-- Prove2me | solution 1 for GlobalTheory.NormRatio.finite_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T00:57:49.061779+00:00
-- url     : https://prove2.me/submissions/f2beda2f-d764-45ec-abd1-64d02b41f0ef

import Mathlib
import Definitions.hex_2d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodModModT
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_97.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVectorIsThetaFunctionDefinitePairStatement
import Definitions.hex_3e.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepRealFixesFockMaximalMinorsStatement
import Definitions.hex_0c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDefiniteUnitaryQuotientEqClassSumStatement
import Definitions.hex_9d.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicThetaReadsCurveThetaFunctionStatement
import Definitions.hex_7c.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockVacuumOfReadsGaussianEntireStatement
import Definitions.hex_e4.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MovedThetaFunctionsReadOfMovedVacuumReadsStatement
import Definitions.hex_7d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumFinitePartMovesVacuumAsThetaModelStatement
import Definitions.hex_77.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCongLevelOfIsBlockLevel
import Definitions.hex_dd.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeFormAnisoOfGlobalEuler
import Definitions.hex_54.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexBlockLevel
import Definitions.hex_14.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlphaHFinIdlIncU
import Definitions.hex_73.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottomPairsExistEveryTupleOfCmThetaHypotheses
import Definitions.hex_7f.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetVecMemThetaSpace
import Definitions.hex_86.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FockMatrixCoefficientSplitsRealFiniteFactors
import Definitions.hex_7b.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaChainStepFockVectorSphericalOffS
import Definitions.hex_ca.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PartialNormalizingFactorProductAnalyticNeZero
import Definitions.hex_96.hex_82.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsInnerEqFockInnerProductMulNorm
import Definitions.hex_e6.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockPolynomialVectorInjectiveNonzeroVacuum
import Definitions.hex_da.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsThetaIsLatticeVacuumFockPureTensor
import Definitions.hex_09.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaPairingInvariant
import Definitions.hex_60.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsIsParamFunOne
import Definitions.hex_48.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsValCharTwist
import Definitions.hex_2c.hex_16.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EventuallyCongOne
import Definitions.hex_bb.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockFormMinorProductEqProdHookProducts
import Definitions.hex_bf.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_JointHarmonicsLowestKTypeCoefficientReal
import Definitions.hex_4b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNeZeroOfIsVacO
import Definitions.hex_8f.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaDoublingPairDataIdentityCartanStatement
import Definitions.hex_ee.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardLatticeSelfDualAndIntegralIffStabilizesStatement
import Definitions.hex_35.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingIntegrandIntegrableOfCoefficientConstComStatement
import Definitions.hex_1b.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSelfDualLatticeVacuumReadingStatement
import Definitions.hex_c3.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaCosetIndicatorReadingSphericalOffModulusStatement
import Definitions.hex_ec.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepKeepsSphericalOfLatticeStabilizerStatement
import Definitions.hex_63.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharEqOfFinitePartPowerInverseStatement
import Definitions.hex_ef.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareNuUnramifiedOffPairPartialLPrimitiveStatement
import Definitions.hex_ab.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetVectorOrthogonalTranslateFinitePointStatement
import Definitions.hex_87.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLineReadingAdelicNormEqTorusMeanSquareStatement
import Definitions.hex_de.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaCosetIndicatorReadingNormSqEqVacuumStatement
import Definitions.hex_fe.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardTransversalCongruenceMulNormEqLocalNormStatement
import Definitions.hex_f2.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalIndexLocalNormNormalizingFactorEqPartialStatement
import Definitions.hex_96.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeLFunctionBottomPair
import Theorems.hex_54.hex_d3.Thm_GlobalTheory_NormRatio_isSphOff_sum
import Theorems.hex_99.hex_63.Thm_GlobalTheory_NormRatio_norm_arith
import Theorems.hex_f4.hex_b7.Thm_GlobalTheory_NormRatio_vac_eq_sum
import Theorems.hex_0b.hex_2c.Thm_GlobalTheory_NormRatio_exists_reads_coset
import Theorems.hex_78.hex_75.Thm_GlobalTheory_NormRatio_exists_reads_vacuum
import Theorems.hex_c3.hex_54.Thm_GlobalTheory_NormRatio_mem_openOff
import Theorems.hex_b2.hex_3f.Thm_GlobalTheory_NormRatio_norm_transl
import Theorems.hex_ac.hex_c4.Thm_GlobalTheory_NormRatio_supp_transl
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_3b.hex_98.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_std
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_4f.hex_8a.Thm_Formalism_L2_SG_Pf_Tau_t0
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_3d.hex_da.Thm_Formalism_L2_Th1_Top_CAux_frame
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_ce.hex_e1.Thm_GlobalTheory_Core_Rk_TrueD_elim
import Theorems.hex_85.hex_91.Thm_GlobalTheory_Core_Rk_TrueE_elim
import Theorems.hex_3a.hex_07.Thm_GlobalTheory_Core_Rk_TrueF_elim
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_a9.hex_32.Thm_GlobalTheory_FunObj_a_le
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_a3.hex_4c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_RealDirectionThetaNonzero_ThetaFacts_std
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_d1.hex_d0.Thm_GlobalTheory_NormExact_IsExact_setup
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_5d.hex_5d.Thm_GlobalTheory_SW_TensVac_Good_vac
import Theorems.hex_3c.hex_ed.Thm_GlobalTheory_T_card_transversal_congruence_mul_norm_eq_localNorm
import Theorems.hex_54.hex_0e.Thm_GlobalTheory_T_cosetVector_orthogonal_translate_finite_point
import Theorems.hex_f0.hex_85.Thm_GlobalTheory_T_exists_selfDualLattice_vacuumReading
import Theorems.hex_0d.hex_8d.Thm_GlobalTheory_T_standardLattice_selfDual_and_integral_iff_stabilizes
import Theorems.hex_44.hex_c6.Thm_GlobalTheory_T_thetaCosetIndicatorReading_normSq_eq_absNorm_inv_mul_vacuum
import Theorems.hex_d0.hex_35.Thm_GlobalTheory_T_thetaCosetIndicatorReading_spherical_off_modulus
import Theorems.hex_c6.hex_9b.Thm_GlobalTheory_T_thetaLineReading_adelicNorm_eq_torusMeanSquare
import Theorems.hex_25.hex_2f.Thm_GlobalTheory_T_weilRep_keeps_spherical_of_lattice_stabilizer
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_0b.hex_f2.Thm_MassDataMassesW_NRatW_std
import Theorems.hex_2d.hex_f1.Thm_PI_BiaddZpLinW_t0
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory IsDedekindDomain UniqueFactorizationMonoid
open scoped Classical Pointwise
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open GlobalTheory.NormSum (Pair Tup minorPol ratG intG Cls gam)
open GlobalTheory.NormDict GlobalTheory.NormExact GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum
open GlobalTheory.SqTop (modT)
open GlobalTheory.BottomIPData (sfB)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl Lat IsFockVec IsSphOff volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip)
open GlobalTheory.Core.Rk.IP (openOff integrand wcoef)
open GlobalTheory.StdLoc (glVol blockIdx)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.NormRatio
open GlobalTheory GlobalTheory.NormRatio
variable {D : D7} {δ t0 : ℂ} {Q : ℕ} {P : Pair D ⊤ δ t0 Q} {X : Data P} {r : D.host.E}
namespace GlobalTheory.NormRatio
theorem _root_.solution (hI : GlobalTheory.NormSum.Inp D) (h : IsExact P X r) {𝔪 : Ideal (𝓞 D.host.E)} {Sf : Finset (FinPl D)} {o : ℕ}
    (hm : GoodMod D 𝔪 Sf) (hstd : IsStdDatum P 𝔪 o) (ho : o + P.a ≤ P.d) :
    (∃ LB : Lat X.B, IsSelfDualC X.B LB ∧ IsSphOff X.ψ X.A X.B (stdLat X.A) LB Sf X.vac) ∧
    ∀ (ν : Measure (WO X.A X.B)) (𝓕 : Set (WO X.A X.B)), IsCovolOne (ratL X.B X.A) ν 𝓕 →
      ip X.A X.B ν 𝓕 X.vac X.vac = (locNorm D 𝔪 P.a (P.d - P.a) : ℂ) * (vacNorm D ⊤ δ t0 P.a P.d : ℂ) ∧
      ∀ x, x ∉ intG D P.a → X.ιA x ∈ openOff X.A (stdLat X.A) Sf → ip X.A X.B ν 𝓕 (X.om (X.ιA x, 1) X.vac) X.vac = 0 := by
  obtain ⟨R, hR, hRu, hF⟩ := hstd
  refine (exists_reads_coset h hm.1 o).elim fun φ hφ => ?_
  refine (exists_reads_vacuum h).elim fun f₀ hf₀ => ?_
  refine (GlobalTheory.T.exists_selfDualLattice_vacuumReading X.ψ X.θ X.A X.B X.rkA X.rkB δ r h.setup).elim fun LB ⟨hLB, hz, hsph⟩ => ?_
  have hs₀ := hsph P.e0 P.vac.1 f₀ hf₀
  have hsd := (GlobalTheory.T.standardLattice_selfDual_and_integral_iff_stabilizes X.A P.a (X.ιA 1) 1 h.std.frame.gramA X.rkA (h.std.ptA 1)).1
  have hv := vac_eq_sum hI h hm.1 hF hφ
  have hsφ := GlobalTheory.T.thetaCosetIndicatorReading_spherical_off_modulus P X r h 𝔪 Sf o hm LB hLB hz f₀ φ hf₀ hs₀ hφ
  have hs := isSphOff_sum R (fun y => X.om (X.ιA y, 1) φ) fun y hy =>
    GlobalTheory.T.weilRep_keeps_spherical_of_lattice_stabilizer X.ψ X.A X.B X.χA X.χB X.om h.weil _ _ hsd hLB Sf _ (mem_openOff h (hR y hy) Sf) φ hφ.1 hsφ
  refine ⟨⟨LB, hLB, by rw [hv]; exact hs⟩, fun ν 𝓕 hν => ?_⟩
  have horth := GlobalTheory.T.cosetVector_orthogonal_translate_finite_point P X r h 𝔪 Sf o hm LB hLB hz f₀ φ hf₀ hs₀ hφ ho ν 𝓕 hν
  refine ⟨?_, fun x hx hx' => by rw [hv]; exact supp_transl h hR hφ.1 hν horth hx hx'⟩
  have h3 := GlobalTheory.T.thetaCosetIndicatorReading_normSq_eq_absNorm_inv_mul_vacuum P X r h 𝔪 Sf o hm LB hLB hz f₀ φ hf₀ hs₀ hφ ν 𝓕 hν
  have h4 := GlobalTheory.T.thetaLineReading_adelicNorm_eq_torusMeanSquare X.ψ X.θ X.A X.B X.rkA X.rkB δ r h.setup LB hLB hz P.e0 P.vac.1 f₀ hf₀ hs₀ ν 𝓕 hν
  have h5 := GlobalTheory.T.card_transversal_congruence_mul_norm_eq_localNorm D 𝔪 hm.1 hm.2.1 P.a (P.d - P.a) R hR hRu
  rw [Nat.add_sub_cancel' P.a_le] at h5
  have h6 := norm_transl h hR hRu hφ.1 hν horth
  exact norm_arith (by rw [hv]; exact h6) h3 h4 P.vac.2.2.1 h5
end GlobalTheory.NormRatio
