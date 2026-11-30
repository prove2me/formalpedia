-- Prove2me | solution 1 for LIDT.MIPStarRE.LDT.Pasting.gHatRotatedHalfProduct_lastReverse_eq_conjTranspose_lastFront
-- status  : ACCEPTED   (prove)
-- author  : @Dengnifer
-- created : 2026-10-27T16:29:11.733934+00:00
-- url     : https://prove2.me/submissions/e1c6bfd7-488a-4fda-9d5b-afe7d74497f2

-- Generated proof for MIPStarRE.LDT.Pasting.gHatRotatedHalfProduct_lastReverse_eq_conjTranspose_lastFront.
import Definitions.hex_34.hex_ec.Def_LIDT_MIPStarRE_LDT_Basic_AxisParallelLine
import Definitions.hex_2e.hex_d7.Def_LIDT_MIPStarRE_LDT_Basic_DiagonalLine
import Definitions.hex_b8.hex_85.Def_LIDT_MIPStarRE_LDT_Basic_Distribution
import Definitions.hex_20.hex_c0.Def_LIDT_MIPStarRE_LDT_Basic_DistributionAvg
import Definitions.hex_6a.hex_59.Def_LIDT_MIPStarRE_LDT_Basic_DistributionUniformSums
import Definitions.hex_aa.hex_44.Def_LIDT_MIPStarRE_LDT_Basic_LinePolynomialEmbedding
import Definitions.hex_b0.hex_4d.Def_LIDT_MIPStarRE_LDT_Basic_LinePolynomials
import Definitions.hex_3e.hex_8c.Def_LIDT_MIPStarRE_LDT_Basic_LowDegreePolynomial
import Definitions.hex_1c.hex_cc.Def_LIDT_MIPStarRE_LDT_Basic_MeasurementLift
import Definitions.hex_17.hex_1a.Def_LIDT_MIPStarRE_LDT_Basic_OpFamily
import Definitions.hex_eb.hex_96.Def_LIDT_MIPStarRE_LDT_Basic_OperatorExpectations
import Definitions.hex_0a.hex_11.Def_LIDT_MIPStarRE_LDT_Basic_PMFAverages
import Definitions.hex_9b.hex_cc.Def_LIDT_MIPStarRE_LDT_Basic_PMFUniformAverages
import Definitions.hex_a3.hex_4d.Def_LIDT_MIPStarRE_LDT_Basic_ParametersBase
import Definitions.hex_15.hex_b4.Def_LIDT_MIPStarRE_LDT_Basic_ParametersFiniteAnswers
import Definitions.hex_54.hex_25.Def_LIDT_MIPStarRE_LDT_Basic_QuantumState
import Definitions.hex_ea.hex_1a.Def_LIDT_MIPStarRE_LDT_Basic_SubMeasurementCore
import Definitions.hex_ed.hex_07.Def_LIDT_MIPStarRE_LDT_Basic_SubMeasurementFamilies
import Definitions.hex_d1.hex_86.Def_LIDT_MIPStarRE_LDT_Basic_TensorPlacement
import Definitions.hex_fb.hex_39.Def_LIDT_MIPStarRE_LDT_CommutativityPoints_Approximation
import Definitions.hex_b4.hex_4e.Def_LIDT_MIPStarRE_LDT_CommutativityPoints_Defs
import Definitions.hex_ef.hex_38.Def_LIDT_MIPStarRE_LDT_CommutativityPoints_SharedHelpers_SharedLine
import Definitions.hex_69.hex_59.Def_LIDT_MIPStarRE_LDT_Commutativity_Defs_Core
import Definitions.hex_49.hex_44.Def_LIDT_MIPStarRE_LDT_Commutativity_Defs_Normalization
import Definitions.hex_c3.hex_27.Def_LIDT_MIPStarRE_LDT_Commutativity_Defs_Stability
import Definitions.hex_11.hex_e4.Def_LIDT_MIPStarRE_LDT_Commutativity_EvaluatedSliceBounds_PhaseOneThree
import Definitions.hex_bf.hex_96.Def_LIDT_MIPStarRE_LDT_Commutativity_GCommStability_Scalar_First
import Definitions.hex_ae.hex_40.Def_LIDT_MIPStarRE_LDT_Commutativity_GCommStability_Scalar_RawSecond
import Definitions.hex_5e.hex_c2.Def_LIDT_MIPStarRE_LDT_Commutativity_Main_Auxiliary_HEvalTransport
import Definitions.hex_d3.hex_ea.Def_LIDT_MIPStarRE_LDT_Commutativity_Main_Auxiliary_ScalarMarginalization
import Definitions.hex_0a.hex_2c.Def_LIDT_MIPStarRE_LDT_Commutativity_Scaffold_Core
import Definitions.hex_57.hex_f3.Def_LIDT_MIPStarRE_LDT_Commutativity_Scaffold_Products
import Definitions.hex_03.hex_26.Def_LIDT_MIPStarRE_LDT_Commutativity_ScalarApproximation_Core
import Definitions.hex_e5.hex_6c.Def_LIDT_MIPStarRE_LDT_Commutativity_ScalarApproximation_PaperChainPhaseFive
import Definitions.hex_f4.hex_17.Def_LIDT_MIPStarRE_LDT_Commutativity_ScalarApproximation_ProcessedG_MainChain
import Definitions.hex_24.hex_76.Def_LIDT_MIPStarRE_LDT_Commutativity_ScalarApproximation_ProcessedG_PhaseTwo
import Definitions.hex_46.hex_e3.Def_LIDT_MIPStarRE_LDT_Commutativity_Transport_FullSlice_Averages
import Definitions.hex_49.hex_9f.Def_LIDT_MIPStarRE_LDT_Commutativity_Transport_FullSlice_Machinery_Marginalization_Core
import Definitions.hex_ca.hex_a2.Def_LIDT_MIPStarRE_LDT_Commutativity_Transport_FullSlice_Machinery_Marginalization_Y
import Definitions.hex_c4.hex_92.Def_LIDT_MIPStarRE_LDT_Commutativity_Transport_FullSlice_Machinery_Normalization
import Definitions.hex_d8.hex_a0.Def_LIDT_MIPStarRE_LDT_Commutativity_Transport_Pullback
import Definitions.hex_73.hex_c7.Def_LIDT_MIPStarRE_LDT_ExpansionHypercubeGraph_Defs_Core
import Definitions.hex_a4.hex_6f.Def_LIDT_MIPStarRE_LDT_GlobalVariance_Defs_Core
import Definitions.hex_17.hex_b4.Def_LIDT_MIPStarRE_LDT_MainInductionStep_Defs
import Definitions.hex_ff.hex_c2.Def_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_Defs
import Definitions.hex_2b.hex_8a.Def_LIDT_MIPStarRE_LDT_Pasting_ComparisonLemmas_CommuteGHalfSandwich_MoveChain_BackChain
import Definitions.hex_4f.hex_fe.Def_LIDT_MIPStarRE_LDT_Pasting_ComparisonLemmas_CommuteGHalfSandwich_MoveChain_Base
import Definitions.hex_31.hex_c3.Def_LIDT_MIPStarRE_LDT_Pasting_ComparisonLemmas_CommuteGHalfSandwich_MoveChain_Chain
import Definitions.hex_07.hex_08.Def_LIDT_MIPStarRE_LDT_Pasting_ComparisonLemmas_CommuteGHalfSandwich_MoveChain_FlatChain
import Definitions.hex_d1.hex_8f.Def_LIDT_MIPStarRE_LDT_Pasting_ComparisonLemmas_CommuteGHalfSandwich_MoveChain_Lifting
import Definitions.hex_2b.hex_16.Def_LIDT_MIPStarRE_LDT_Pasting_ComparisonLemmas_CommuteGHalfSandwich_Setup_Definitions
import Definitions.hex_dd.hex_60.Def_LIDT_MIPStarRE_LDT_Pasting_ComparisonLemmas_LdSandwichLineOnePoint_Endpoint
import Definitions.hex_06.hex_c2.Def_LIDT_MIPStarRE_LDT_Pasting_ComparisonLemmas_LdSandwichLineOnePoint_EndpointEquivs
import Definitions.hex_4d.hex_69.Def_LIDT_MIPStarRE_LDT_Pasting_Core_LdGbcon
import Definitions.hex_d2.hex_59.Def_LIDT_MIPStarRE_LDT_Pasting_Defs_Families
import Definitions.hex_15.hex_1b.Def_LIDT_MIPStarRE_LDT_Pasting_Defs_Interpolation
import Definitions.hex_d1.hex_c8.Def_LIDT_MIPStarRE_LDT_Pasting_Defs_Tuples
import Definitions.hex_34.hex_bf.Def_LIDT_MIPStarRE_LDT_Pasting_Sandwich_GHatSandwich
import Definitions.hex_55.hex_91.Def_LIDT_MIPStarRE_LDT_Pasting_Sandwich_PastedFamilies
import Definitions.hex_a5.hex_68.Def_LIDT_MIPStarRE_LDT_Pasting_Sandwich_Switcheroo
import Definitions.hex_2c.hex_b4.Def_LIDT_MIPStarRE_LDT_Pasting_Statements
import Definitions.hex_21.hex_b8.Def_LIDT_MIPStarRE_LDT_Pasting_SwitcherooContraction_ScalarTerms
import Definitions.hex_06.hex_35.Def_LIDT_MIPStarRE_LDT_Pasting_SwitcherooContraction_Split
import Definitions.hex_9f.hex_99.Def_LIDT_MIPStarRE_LDT_Pasting_SwitcherooSetup_Centers
import Definitions.hex_fb.hex_65.Def_LIDT_MIPStarRE_LDT_Pasting_SwitcherooSetup_Terms
import Definitions.hex_a8.hex_86.Def_LIDT_MIPStarRE_LDT_Preliminaries_BipartiteSelfConsistency_Completion
import Definitions.hex_63.hex_90.Def_LIDT_MIPStarRE_LDT_Preliminaries_BipartiteSelfConsistency_Core
import Definitions.hex_3a.hex_a8.Def_LIDT_MIPStarRE_LDT_Preliminaries_BipartiteSelfConsistency_Local
import Definitions.hex_c1.hex_04.Def_LIDT_MIPStarRE_LDT_Preliminaries_CauchySchwarz
import Definitions.hex_42.hex_ac.Def_LIDT_MIPStarRE_LDT_Preliminaries_ComparisonCore
import Definitions.hex_c7.hex_b2.Def_LIDT_MIPStarRE_LDT_Preliminaries_CompletionTransfer
import Definitions.hex_17.hex_74.Def_LIDT_MIPStarRE_LDT_Preliminaries_Defs
import Definitions.hex_bd.hex_d1.Def_LIDT_MIPStarRE_LDT_Preliminaries_DistanceBounds
import Definitions.hex_55.hex_3e.Def_LIDT_MIPStarRE_LDT_Preliminaries_PolynomialAgreement
import Definitions.hex_f5.hex_c1.Def_LIDT_MIPStarRE_LDT_Preliminaries_Polynomials
import Definitions.hex_6b.hex_95.Def_LIDT_MIPStarRE_LDT_Preliminaries_SelfConsistency_Extensions
import Definitions.hex_fc.hex_e5.Def_LIDT_MIPStarRE_LDT_Preliminaries_SwitchSandwichMain_Completeness
import Definitions.hex_b3.hex_e5.Def_LIDT_MIPStarRE_LDT_Preliminaries_SwitchSandwichPrep_ApproxDelta
import Definitions.hex_ad.hex_e7.Def_LIDT_MIPStarRE_LDT_Preliminaries_SwitchSandwichPrep_Core
import Definitions.hex_21.hex_d5.Def_LIDT_MIPStarRE_LDT_Preliminaries_SwitchSandwichPrep_InnerProduct
import Definitions.hex_f7.hex_27.Def_LIDT_MIPStarRE_LDT_Preliminaries_Triangles_Core
import Definitions.hex_37.hex_a2.Def_LIDT_MIPStarRE_LDT_Tactic_QuantumNonneg
import Definitions.hex_cc.hex_12.Def_LIDT_MIPStarRE_LDT_Test_Defs
import Definitions.hex_8a.hex_1f.Def_LIDT_MIPStarRE_LDT_Test_StrategyCore
import Definitions.hex_35.hex_58.Def_LIDT_MIPStarRE_LDT_Test_StrategyFailures
import Definitions.hex_5d.hex_4e.Def_LIDT_MIPStarRE_LDT_Test_StrategyPolynomialFamilies
import Definitions.hex_94.hex_1c.Def_LIDT_MIPStarRE_LDT_Test_StrategyRole_Algebra
import Definitions.hex_d0.hex_76.Def_LIDT_MIPStarRE_LDT_Test_StrategyRole_Core
import Definitions.hex_f9.hex_2d.Def_LIDT_MIPStarRE_Quantum_FiniteMatrix_Basic
import Definitions.hex_a0.hex_ba.Def_LIDT_MIPStarRE_Quantum_FiniteMatrix_BlockDiagonal
import Definitions.hex_11.hex_64.Def_LIDT_MIPStarRE_Quantum_FiniteMatrix_NormalizedTrace
import Definitions.hex_0f.hex_41.Def_LIDT_MIPStarRE_Quantum_FiniteMatrix_Order
import Definitions.hex_39.hex_05.Def_LIDT_MIPStarRE_Quantum_FiniteMatrix_TracePairing
import Definitions.hex_c1.hex_e3.Def_LIDT_MIPStarRE_Quantum_Measurement
import Mathlib
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.RingTheory.MvPolynomial.Basic
import Theorems.hex_5f.hex_b9.Thm_LIDT_MIPStarRE_LDT_Pasting_gHatHalfProduct_lastReverse_eq_conjTranspose

open scoped _root_.Matrix

namespace LIDT.MIPStarRE.LDT
end LIDT.MIPStarRE.LDT
namespace LIDT.MIPStarRE.LDT.Commutativity
end LIDT.MIPStarRE.LDT.Commutativity
namespace LIDT.MIPStarRE.LDT.Commutativity.GCommStability.Scalar
end LIDT.MIPStarRE.LDT.Commutativity.GCommStability.Scalar
namespace LIDT.MIPStarRE.LDT.CommutativityPoints
end LIDT.MIPStarRE.LDT.CommutativityPoints
namespace LIDT.MIPStarRE.LDT.Pasting
end LIDT.MIPStarRE.LDT.Pasting
namespace LIDT.MIPStarRE.LDT.Preliminaries
end LIDT.MIPStarRE.LDT.Preliminaries

namespace LIDT

end LIDT

open LIDT
/-!
# Section 12 pasting: line one-point transport — prefix moved lemmas

Internal helper module; part of the file-split for `#1127`.

## References

- `references/ldt-paper/ld-pasting.tex`
- `blueprint/src/chapter/ch09_pasting.tex`
-/

@[expose] public section

open LIDT.MIPStarRE.LDT.Pasting

open MIPStarRE.LDT
open MIPStarRE.LDT.ExpansionHypercubeGraph
open MIPStarRE.LDT.CommutativityPoints
open scoped BigOperators MatrixOrder _root_.Matrix ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem solution
    (params : _root_.LIDT.MIPStarRE.LDT.Parameters)
    [_root_.LIDT.MIPStarRE.LDT.FieldModel params.q]
    (family : _root_.LIDT.MIPStarRE.LDT.IdxPolyFamily params ι) :
    ∀ i (xs : _root_.LIDT.MIPStarRE.LDT.PointTuple params (i + 1)) (gs : _root_.LIDT.MIPStarRE.LDT.Pasting.GHatTupleOutcome params (i + 1)),
      _root_.LIDT.MIPStarRE.LDT.Pasting.gHatRotatedHalfProductOutcomeOperator params family (i + 1)
          ((_root_.LIDT.MIPStarRE.LDT.Pasting.pointTupleLastReverseEquiv params i) xs)
          ((_root_.LIDT.MIPStarRE.LDT.Pasting.gHatTupleOutcomeLastReverseEquiv params i) gs) =
        (_root_.LIDT.MIPStarRE.LDT.Pasting.gHatHalfProductOutcomeOperator params family (i + 1)
          ((_root_.LIDT.MIPStarRE.LDT.Pasting.pointTupleLastFrontEquiv params i) xs)
          ((_root_.LIDT.MIPStarRE.LDT.Pasting.gHatTupleOutcomeLastFrontEquiv params i) gs))ᴴ := by
  intro i
  cases i with
  | zero =>
      intro xs gs
      have hhead :
          ((_root_.LIDT.MIPStarRE.LDT.Pasting.gHatIdxMeas params family (xs 0)).outcome (gs 0))ᴴ =
            (_root_.LIDT.MIPStarRE.LDT.Pasting.gHatIdxMeas params family (xs 0)).outcome (gs 0) := by
        exact (_root_.LIDT.MIPStarRE.LDT.Pasting.gHatIdxMeas params family (xs 0)).outcome_hermitian (gs 0)
      simp [_root_.LIDT.MIPStarRE.LDT.Pasting.pointTupleLastReverseEquiv, _root_.LIDT.MIPStarRE.LDT.Pasting.gHatTupleOutcomeLastReverseEquiv,
        _root_.LIDT.MIPStarRE.LDT.Pasting.pointTupleLastFrontEquiv, _root_.LIDT.MIPStarRE.LDT.Pasting.gHatTupleOutcomeLastFrontEquiv,
        _root_.LIDT.MIPStarRE.LDT.Pasting.gHatRotatedHalfProductOutcomeOperator, _root_.LIDT.MIPStarRE.LDT.Pasting.gHatHalfProductOutcomeOperator, hhead]
  | succ i =>
      intro xs gs
      let xsPrefix : _root_.LIDT.MIPStarRE.LDT.PointTuple params (i + 1) := fun j => xs ⟨j.1, by omega⟩
      let gsPrefix : _root_.LIDT.MIPStarRE.LDT.Pasting.GHatTupleOutcome params (i + 1) := fun j => gs ⟨j.1, by omega⟩
      have htail :
          _root_.LIDT.MIPStarRE.LDT.Pasting.pointTupleTail ((_root_.LIDT.MIPStarRE.LDT.Pasting.pointTupleLastReverseEquiv params (i + 1)) xs) =
            (_root_.LIDT.MIPStarRE.LDT.Pasting.pointTupleLastReverseEquiv params i) xsPrefix := by
        funext j
        cases j using Fin.cases with
        | zero =>
            simp [_root_.LIDT.MIPStarRE.LDT.Pasting.pointTupleTail, _root_.LIDT.MIPStarRE.LDT.Pasting.pointTupleLastReverseEquiv, xsPrefix]
        | succ j =>
            simpa only [_root_.LIDT.MIPStarRE.LDT.Pasting.pointTupleTail, _root_.LIDT.MIPStarRE.LDT.Pasting.pointTupleLastReverseEquiv, Equiv.coe_fn_mk,
              Fin.cons_succ, xsPrefix] using
              congrArg xs (Fin.ext (by
                change i - ((j : ℕ) + 1) = i - 1 - (j : ℕ)
                omega))
      have hgtail :
          _root_.LIDT.MIPStarRE.LDT.Pasting.gHatTupleOutcomeTail ((_root_.LIDT.MIPStarRE.LDT.Pasting.gHatTupleOutcomeLastReverseEquiv params (i + 1)) gs) =
            (_root_.LIDT.MIPStarRE.LDT.Pasting.gHatTupleOutcomeLastReverseEquiv params i) gsPrefix := by
        funext j
        cases j using Fin.cases with
        | zero =>
            simp [_root_.LIDT.MIPStarRE.LDT.Pasting.gHatTupleOutcomeTail, _root_.LIDT.MIPStarRE.LDT.Pasting.gHatTupleOutcomeLastReverseEquiv, gsPrefix]
        | succ j =>
            simpa only [_root_.LIDT.MIPStarRE.LDT.Pasting.gHatTupleOutcomeTail, _root_.LIDT.MIPStarRE.LDT.Pasting.gHatTupleOutcomeLastReverseEquiv,
              Equiv.coe_fn_mk, Fin.cons_succ, gsPrefix] using
              congrArg gs (Fin.ext (by
                change i - ((j : ℕ) + 1) = i - 1 - (j : ℕ)
                omega))
      have hprefixAdj :=
        _root_.LIDT.MIPStarRE.LDT.Pasting.gHatHalfProduct_lastReverse_eq_conjTranspose params family i xsPrefix gsPrefix
      have hhead :
          ((_root_.LIDT.MIPStarRE.LDT.Pasting.gHatIdxMeas params family (xs ⟨i + 1, by omega⟩)).outcome
              (gs ⟨i + 1, by omega⟩))ᴴ =
            (_root_.LIDT.MIPStarRE.LDT.Pasting.gHatIdxMeas params family (xs ⟨i + 1, by omega⟩)).outcome
              (gs ⟨i + 1, by omega⟩) := by
        exact (_root_.LIDT.MIPStarRE.LDT.Pasting.gHatIdxMeas params family (xs ⟨i + 1, by omega⟩)).outcome_hermitian
          (gs ⟨i + 1, by omega⟩)
      have hfront :
          _root_.LIDT.MIPStarRE.LDT.Pasting.gHatHalfProductOutcomeOperator params family (i + 1 + 1)
              ((_root_.LIDT.MIPStarRE.LDT.Pasting.pointTupleLastFrontEquiv params (i + 1)) xs)
              ((_root_.LIDT.MIPStarRE.LDT.Pasting.gHatTupleOutcomeLastFrontEquiv params (i + 1)) gs) =
            (_root_.LIDT.MIPStarRE.LDT.Pasting.gHatIdxMeas params family (xs ⟨i + 1, by omega⟩)).outcome
                (gs ⟨i + 1, by omega⟩) *
              _root_.LIDT.MIPStarRE.LDT.Pasting.gHatHalfProductOutcomeOperator params family (i + 1) xsPrefix gsPrefix := by
        have hfrontTail :
            _root_.LIDT.MIPStarRE.LDT.Pasting.pointTupleTail ((_root_.LIDT.MIPStarRE.LDT.Pasting.pointTupleLastFrontEquiv params (i + 1)) xs) =
              xsPrefix := by
          funext j
          simp [_root_.LIDT.MIPStarRE.LDT.Pasting.pointTupleTail, _root_.LIDT.MIPStarRE.LDT.Pasting.pointTupleLastFrontEquiv, xsPrefix]
        have hfrontGTail :
            _root_.LIDT.MIPStarRE.LDT.Pasting.gHatTupleOutcomeTail ((_root_.LIDT.MIPStarRE.LDT.Pasting.gHatTupleOutcomeLastFrontEquiv params (i + 1)) gs) =
              gsPrefix := by
          funext j
          simp [_root_.LIDT.MIPStarRE.LDT.Pasting.gHatTupleOutcomeTail, _root_.LIDT.MIPStarRE.LDT.Pasting.gHatTupleOutcomeLastFrontEquiv, gsPrefix]
        rw [_root_.LIDT.MIPStarRE.LDT.Pasting.gHatHalfProductOutcomeOperator]
        rw [hfrontTail, hfrontGTail]
        simp [_root_.LIDT.MIPStarRE.LDT.Pasting.pointTupleLastFrontEquiv, _root_.LIDT.MIPStarRE.LDT.Pasting.gHatTupleOutcomeLastFrontEquiv]
      rw [_root_.LIDT.MIPStarRE.LDT.Pasting.gHatRotatedHalfProductOutcomeOperator]
      rw [htail, hgtail]
      rw [hprefixAdj]
      rw [hfront, Matrix.conjTranspose_mul, hhead]
      rfl
