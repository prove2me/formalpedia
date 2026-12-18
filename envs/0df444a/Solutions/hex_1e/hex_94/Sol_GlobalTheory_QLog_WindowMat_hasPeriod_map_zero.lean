-- Prove2me | solution 1 for GlobalTheory.QLog.WindowMat.hasPeriod_map_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T04:38:37.096156+00:00
-- url     : https://prove2.me/submissions/8708df1a-43a4-4e1d-b3c5-9973aeab48f2

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_dc.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffFrob
import Definitions.hex_d8.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPDivGroupFormalChartOfConnectedStatement
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartDimAddFinrankDualLieEqHeightStatement
import Definitions.hex_b8.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorsionFreePDThickeningFrameValuationIntegersStatement
import Definitions.hex_b4.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrobeniusMatrixQuasiLogarithmBasisStatement
import Definitions.hex_45.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusMatrixIsUnitAdaptedBasisStatement
import Definitions.hex_65.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusNilpotentModMaximalConnectedPDivGroupStatement
import Definitions.hex_89.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNilDualFrobeniusStatement
import Definitions.hex_69.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdaptedQuasiLogBasisPDivGroupLieDualStatement
import Definitions.hex_1a.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuasiLogarithmOfDualCharacterStatement
import Definitions.hex_37.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalChartHasPeriodLinearIntegralStatement
import Definitions.hex_17.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PdDivGroupChartFormsBasisAndDifferentialStatement
import Definitions.hex_b7.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocalizationAway
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
import Definitions.hex_57.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateSandwichOfPrismaticDieudonne
import Definitions.hex_e5.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedInOfQuasiLogarithm
import Definitions.hex_b3.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawCoboundaryOneMapEqZero
import Definitions.hex_22.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniquePeriodQuasiLogarithmPDivGroupStatement
import Definitions.hex_d2.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogarithmPeriodFrobeniusTwistStatement
import Definitions.hex_d0.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasPeriodReduceAlongThetaToIntegersStatement
import Definitions.hex_0c.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogarithmPeriodEqTangentHodgeTateStatement
import Definitions.hex_c9.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFormalGroupLawLiftOfSurjectiveStatement
import Definitions.hex_61.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftAdaptedBasisQuasiLogarithmsFrameStatement
import Definitions.hex_1f.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogarithmIntegersAdaptedBasisNoLieComponentsStatement
import Definitions.hex_04.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentEqZeroOfFormalGroupLawCoboundaryOneEqZeroStatement
import Definitions.hex_e5.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasPeriodIntegral
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_4c.hex_40.Thm_GlobalTheory_BasisTrans_in_zero
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_aa.hex_c6.Thm_GlobalTheory_QLogDefect_in_zero
import Theorems.hex_5c.hex_7d.Thm_GlobalTheory_QLog_WindowMat_din_of_in
import Theorems.hex_89.hex_5b.Thm_GlobalTheory_QLog_WindowMat_hasPeriod_zero
import Theorems.hex_a8.hex_02.Thm_GlobalTheory_QLog_Window_in_zero
import Theorems.hex_ee.hex_2a.Thm_GlobalTheory_ReduceBasis_in_zero
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_d2.hex_82.Thm_GlobalTheory_T_formalChart_hasPeriod_linear_integral
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory.QLog.Window
open GlobalTheory GlobalTheory.QLog GlobalTheory.QLog.WindowMat
variable {p : ℕ} [Fact p.Prime] {C : Type} [Field C] [IsAlgClosed C] [CharZero C]
  {v : Valuation C NNReal} {O : Type} [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O] [IsDomain O] (hv : v.Integers O) {ε : PreTilt O p}
  (hε : IsPrimitiveSystem ε) (F : BFrame ε) {G : PDivGroup p O} {d : ℕ} (c : QLog.Chart G d)
  {μ' : Fin d → MvPowerSeries (Fin d ⊕ Fin d) F.B} (hL : IsLift F.θ μ')
  (hμ : ∀ i, map F.θ (μ' i) = c.μ i)
include hv hε hL hμ
namespace GlobalTheory.QLog.WindowMat
theorem _root_.solution (t : G.Tate) (s : MvPowerSeries (Fin d) F.B) (hs : constantCoeff s = 0) :
    c.HasPeriod F.θ t (map (algebraMap F.B F.Q) s) 0 := by
  have hz := hasPeriod_zero c F.frame t
  have hd : DIn (⊤ : Ideal F.B) (0 : MvPowerSeries (Fin d) F.Q) := din_of_in (in_zero ⊤)
  first
  | exact (GlobalTheory.T.formalChart_hasPeriod_linear_integral p C v O hv ε hε F G d c μ' hL hμ 0 0 t 0 0 0 hd hz hz).2 s hs
  | exact (GlobalTheory.T.formalChart_hasPeriod_linear_integral p C v O hv ε hε F G d c μ' hL hμ 0 0 t 0 0 0 hz hz).2 s hs
end GlobalTheory.QLog.WindowMat
