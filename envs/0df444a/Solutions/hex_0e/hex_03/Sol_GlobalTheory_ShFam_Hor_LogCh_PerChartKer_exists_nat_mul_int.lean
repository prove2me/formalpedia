-- Prove2me | solution 1 for GlobalTheory.ShFam.Hor.LogCh.PerChartKer.exists_nat_mul_int
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-17T03:31:51.568766+00:00
-- url     : https://prove2.me/submissions/a7ac4e2c-c08c-438a-8ffa-be26a6a4ce75

import Mathlib
import Definitions.hex_2d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLieBase
import Definitions.hex_c4.hex_5c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgePeriodGram
import Definitions.hex_80.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeChartBoundsOfSchurLemW
import Definitions.hex_59.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PerValNeZero
import Definitions.hex_bc.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExponentialChartAtPoint
import Definitions.hex_dd.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExponentialOfSemiAbelianFibreLinearChange
import Definitions.hex_a2.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CombMatAddMul
import Definitions.hex_3f.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodMatrixBoundaryExtensionMonodromyPosSemidefStatement
import Definitions.hex_c4.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConstIntegralCoordsLatticeSection
import Definitions.hex_61.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PunctPolydiscUniversalCoverOpenConvexExpAnalytic
import Definitions.hex_86.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetNeZeroOfImHermFormIntegralRealBasis
import Definitions.hex_66.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RatLinearIndependentCoordsOfRealIndependent
import Definitions.hex_22.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoisotropicSublatticeOfTorsionCount
import Definitions.hex_8f.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PunctPolydiscCoverLatticeBasisRealHolomorphicStatement
import Definitions.hex_5b.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ComplexMatrixEqOfHermFormImEqRealSpanStatement
import Definitions.hex_8a.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermFormImIntMatrixTransposeNegStatement
import Definitions.hex_fc.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermFormImIntCombinationEqConjMulStatement
import Definitions.hex_be.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermFormImIntCombinationDotProductStatement
import Definitions.hex_cc.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoeffMatrixMulEqOfSameIntCombinationsStatement
import Definitions.hex_4e.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRationalSymplecticBasisAdaptedCoisotropicStatement
import Definitions.hex_49.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntIsometryFixingRowSpaceSymplecticShiftStatement
import Definitions.hex_7c.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCommonDenominatorRatMatricesStatement
import Definitions.hex_d8.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RiemannRelationsRationalCombinationFrameStatement
import Definitions.hex_d3.hex_08.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DifferentiableOnRationalFramePeriodMatrixLogCoveStatement
import Definitions.hex_02.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsUnitDetRationalCombinationFrameClosedBallStatement
import Definitions.hex_cd.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PosDefImPartOnPolydiscOfPuncturedCoverStatement
import Definitions.hex_99.hex_33.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotPeriodMatrixIntVecContinuousBoundaryStatement
import Definitions.hex_eb.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCommonIntKernelPsdBlockNotPosDefStatement
import Definitions.hex_75.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqOnBallOfEqOnPunctPolydiscCoveringExpImageStatement
import Definitions.hex_78.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodChartRescaleBallToUnitPolydiscStatement
import Definitions.hex_20.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombMatMulVecIntCast
import Theorems.hex_8b.hex_e1.Thm_GlobalTheory_PeriodFrame_exists_nat_mul_int
import Theorems.hex_1b.hex_f5.Thm_ReciprocityTheory_ChartRestriction_G_FD_LatticeSpanMembership_exists_nat_mul_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.LieBase
open Classical
open Matrix
open scoped ComplexOrder Topology
open GlobalTheory.ShFam.Hor GlobalTheory.CxPts
open MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.ShFam.Hor.LogCh
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.LogCh GlobalTheory.ShFam.Hor.LogCh.PerChartKer
theorem _root_.solution {g r : ℕ} (ε : Matrix (Fin g) (Fin r) ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∃ e : Matrix (Fin g) (Fin r) ℤ, ∀ i m, (e i m : ℚ) = N * ε i m := by
  refine ⟨∏ p : Fin g × Fin r, (ε p.1 p.2).den, Finset.prod_pos fun p _ => (ε p.1 p.2).den_pos, ?_⟩
  refine ⟨fun i m => (((∏ p : Fin g × Fin r, (ε p.1 p.2).den) / (ε i m).den : ℕ) : ℤ) * (ε i m).num,
    fun i m => ?_⟩
  have hd : (ε i m).den ∣ ∏ p : Fin g × Fin r, (ε p.1 p.2).den :=
    Finset.dvd_prod_of_mem (fun p : Fin g × Fin r => (ε p.1 p.2).den) (Finset.mem_univ (i, m))
  obtain ⟨k, hk⟩ := hd
  simp only
  rw [hk, Nat.mul_div_cancel_left _ (ε i m).den_pos]
  push_cast
  rw [← Rat.mul_den_eq_num]
  ring
