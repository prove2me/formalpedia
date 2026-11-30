-- Prove2me | solution 1 for LIDT.MIPStarRE.LDT.Pasting.interpolateCompletedSlicesFromSupport_restrictAtHeight_poly_eq_get_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @Dengnifer
-- created : 2026-10-27T16:33:33.011617+00:00
-- url     : https://prove2.me/submissions/2c99eefd-7fdd-475e-8b7e-6f13b8390917

-- Generated proof for MIPStarRE.LDT.Pasting.interpolateCompletedSlicesFromSupport_restrictAtHeight_poly_eq_get_of_mem.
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
# Line interpolation: core API

Interpolation-support, vertical-line restriction, and completed-slice
interpolation lemmas from `ld-pasting.tex` that form the foundation for the
line-interpolation estimates.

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
    (params : _root_.LIDT.MIPStarRE.LDT.Parameters) [_root_.LIDT.MIPStarRE.LDT.FieldModel params.q]
    {k : ℕ} (xs : _root_.LIDT.MIPStarRE.LDT.PointTuple params k)
    (hxs : Function.Injective xs)
    (gs : _root_.LIDT.MIPStarRE.LDT.Pasting.GHatTupleOutcome params k)
    (σ : Finset (Fin k))
    (hσsubset : σ ⊆ _root_.LIDT.MIPStarRE.LDT.Pasting.gHatTupleSupport gs)
    (hσcard : σ.card = params.d + 1)
    {i : Fin k} (hi : i ∈ σ) :
    MvPolynomial.eval₂Hom MvPolynomial.C (_root_.LIDT.MIPStarRE.LDT.Polynomial.restrictAtHeightCoordinateMap params (xs i))
      (_root_.LIDT.MIPStarRE.LDT.Pasting.interpolateCompletedSlicesFromSupport params xs gs σ hσsubset hσcard).poly =
      ((gs i).get (by simpa [_root_.LIDT.MIPStarRE.LDT.Pasting.gHatTupleSupport] using hσsubset hi)).poly := by
  let v : Fin k → _root_.LIDT.MIPStarRE.LDT.Scalar params := fun j => _root_.LIDT.MIPStarRE.LDT.decodeScalar (xs j)
  have hvinj : Set.InjOn v (↑σ : Set (Fin k)) := by
    intro a ha b hb hab
    exact hxs (by simpa [v] using congrArg (_root_.LIDT.MIPStarRE.LDT.encodeScalar (params := params)) hab)
  have hcomp :
      ((MvPolynomial.eval₂Hom MvPolynomial.C
          (_root_.LIDT.MIPStarRE.LDT.Polynomial.restrictAtHeightCoordinateMap params (xs i))).comp
        MvPolynomial.C) = MvPolynomial.C := by
    ext r
    simp
  have hx :
      MvPolynomial.eval₂Hom MvPolynomial.C
          (_root_.LIDT.MIPStarRE.LDT.Polynomial.restrictAtHeightCoordinateMap params (xs i))
          (MvPolynomial.X (_root_.LIDT.MIPStarRE.LDT.lastCoord params)) =
        MvPolynomial.C (_root_.LIDT.MIPStarRE.LDT.decodeScalar (xs i)) := by
    simp [_root_.LIDT.MIPStarRE.LDT.Polynomial.restrictAtHeightCoordinateMap, _root_.LIDT.MIPStarRE.LDT.lastCoord]
  unfold _root_.LIDT.MIPStarRE.LDT.Pasting.interpolateCompletedSlicesFromSupport
  simp only
  trans ∑ idx ∈ σ.attach,
      MvPolynomial.eval₂Hom MvPolynomial.C
        (_root_.LIDT.MIPStarRE.LDT.Polynomial.restrictAtHeightCoordinateMap params (xs i))
        (_root_.Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X (_root_.LIDT.MIPStarRE.LDT.lastCoord params))
            (Lagrange.basis σ (fun i : Fin k => _root_.LIDT.MIPStarRE.LDT.decodeScalar (xs i)) idx.1) *
          (MvPolynomial.rename (_root_.LIDT.MIPStarRE.LDT.embedCoord params))
            (_root_.LIDT.MIPStarRE.LDT.Pasting.extractSlicePoly gs idx.1 (hσsubset idx.2)).poly)
  · exact map_sum
      (g := MvPolynomial.eval₂Hom MvPolynomial.C
        (_root_.LIDT.MIPStarRE.LDT.Polynomial.restrictAtHeightCoordinateMap params (xs i)))
      (s := σ.attach)
      (f := fun idx : {j // j ∈ σ} =>
        _root_.Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X (_root_.LIDT.MIPStarRE.LDT.lastCoord params))
            (Lagrange.basis σ (fun i : Fin k => _root_.LIDT.MIPStarRE.LDT.decodeScalar (xs i)) idx.1) *
          (MvPolynomial.rename (_root_.LIDT.MIPStarRE.LDT.embedCoord params))
            (_root_.LIDT.MIPStarRE.LDT.Pasting.extractSlicePoly gs idx.1 (hσsubset idx.2)).poly)
  rw [Finset.sum_eq_single ⟨i, hi⟩]
  · simp_rw [map_mul]
    have hslice :
        MvPolynomial.eval₂Hom MvPolynomial.C
          (_root_.LIDT.MIPStarRE.LDT.Polynomial.restrictAtHeightCoordinateMap params (xs i))
          (MvPolynomial.rename (_root_.LIDT.MIPStarRE.LDT.embedCoord params) (_root_.LIDT.MIPStarRE.LDT.Pasting.extractSlicePoly gs i (hσsubset hi)).poly) =
          (_root_.LIDT.MIPStarRE.LDT.Pasting.extractSlicePoly gs i (hσsubset hi)).poly := by
      rw [MvPolynomial.eval₂Hom_rename, MvPolynomial.eval₂Hom_C_eq_bind₁]
      have hmap :
          _root_.LIDT.MIPStarRE.LDT.Polynomial.restrictAtHeightCoordinateMap params (xs i) ∘ _root_.LIDT.MIPStarRE.LDT.embedCoord params =
            MvPolynomial.X := by
        funext j
        simp [Function.comp, _root_.LIDT.MIPStarRE.LDT.Polynomial.restrictAtHeightCoordinateMap, _root_.LIDT.MIPStarRE.LDT.embedCoord]
      rw [hmap, MvPolynomial.bind₁_X_left]
      rfl
    have hLi :
        MvPolynomial.eval₂Hom MvPolynomial.C
          (_root_.LIDT.MIPStarRE.LDT.Polynomial.restrictAtHeightCoordinateMap params (xs i))
          ((_root_.Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X (_root_.LIDT.MIPStarRE.LDT.lastCoord params))
            (Lagrange.basis σ (fun j : Fin k => _root_.LIDT.MIPStarRE.LDT.decodeScalar (xs j)) i))) = 1 := by
      calc
        MvPolynomial.eval₂Hom MvPolynomial.C
            (_root_.LIDT.MIPStarRE.LDT.Polynomial.restrictAtHeightCoordinateMap params (xs i))
            (_root_.Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X (_root_.LIDT.MIPStarRE.LDT.lastCoord params))
              (Lagrange.basis σ (fun j : Fin k => _root_.LIDT.MIPStarRE.LDT.decodeScalar (xs j)) i))
          = _root_.Polynomial.eval₂
              (((MvPolynomial.eval₂Hom MvPolynomial.C
                  (_root_.LIDT.MIPStarRE.LDT.Polynomial.restrictAtHeightCoordinateMap params (xs i))).comp
                MvPolynomial.C))
              (MvPolynomial.eval₂Hom MvPolynomial.C
                (_root_.LIDT.MIPStarRE.LDT.Polynomial.restrictAtHeightCoordinateMap params (xs i))
                (MvPolynomial.X (_root_.LIDT.MIPStarRE.LDT.lastCoord params)))
              (Lagrange.basis σ (fun j : Fin k => _root_.LIDT.MIPStarRE.LDT.decodeScalar (xs j)) i) := by
                simpa using (_root_.Polynomial.hom_eval₂
                  (p := Lagrange.basis σ (fun j : Fin k => _root_.LIDT.MIPStarRE.LDT.decodeScalar (xs j)) i)
                  (f := MvPolynomial.C)
                  (g := MvPolynomial.eval₂Hom MvPolynomial.C
                    (_root_.LIDT.MIPStarRE.LDT.Polynomial.restrictAtHeightCoordinateMap params (xs i)))
                  (x := MvPolynomial.X (_root_.LIDT.MIPStarRE.LDT.lastCoord params)))
        _ = _root_.Polynomial.eval₂ MvPolynomial.C (MvPolynomial.C (_root_.LIDT.MIPStarRE.LDT.decodeScalar (xs i)))
              (Lagrange.basis σ (fun j : Fin k => _root_.LIDT.MIPStarRE.LDT.decodeScalar (xs j)) i) := by
                calc
                  _root_.Polynomial.eval₂
                      ((MvPolynomial.eval₂Hom MvPolynomial.C
                          (_root_.LIDT.MIPStarRE.LDT.Polynomial.restrictAtHeightCoordinateMap params (xs i))).comp
                        MvPolynomial.C)
                      ((MvPolynomial.eval₂Hom MvPolynomial.C
                          (_root_.LIDT.MIPStarRE.LDT.Polynomial.restrictAtHeightCoordinateMap params (xs i)))
                        (MvPolynomial.X (_root_.LIDT.MIPStarRE.LDT.lastCoord params)))
                      (Lagrange.basis σ (fun j : Fin k => _root_.LIDT.MIPStarRE.LDT.decodeScalar (xs j)) i)
                      = _root_.Polynomial.eval₂
                          ((MvPolynomial.eval₂Hom MvPolynomial.C
                              (_root_.LIDT.MIPStarRE.LDT.Polynomial.restrictAtHeightCoordinateMap params (xs i))).comp
                            MvPolynomial.C)
                          (MvPolynomial.C (_root_.LIDT.MIPStarRE.LDT.decodeScalar (xs i)))
                          (Lagrange.basis σ (fun j : Fin k => _root_.LIDT.MIPStarRE.LDT.decodeScalar (xs j)) i) := by
                            simpa using congrArg
                              (fun x =>
                                _root_.Polynomial.eval₂
                                  ((MvPolynomial.eval₂Hom MvPolynomial.C
                                      (_root_.LIDT.MIPStarRE.LDT.Polynomial.restrictAtHeightCoordinateMap params (xs i))).comp
                                    MvPolynomial.C)
                                  x (Lagrange.basis σ (fun j : Fin k => _root_.LIDT.MIPStarRE.LDT.decodeScalar (xs j)) i))
                              hx
                  _ = _root_.Polynomial.eval₂ MvPolynomial.C (MvPolynomial.C (_root_.LIDT.MIPStarRE.LDT.decodeScalar (xs i)))
                        (Lagrange.basis σ (fun j : Fin k => _root_.LIDT.MIPStarRE.LDT.decodeScalar (xs j)) i) := by
                          simpa [MvPolynomial.eval₂Hom] using congrArg
                            (fun F =>
                              _root_.Polynomial.eval₂ F (MvPolynomial.C (_root_.LIDT.MIPStarRE.LDT.decodeScalar (xs i)))
                                (Lagrange.basis σ (fun j : Fin k => _root_.LIDT.MIPStarRE.LDT.decodeScalar (xs j)) i))
                            hcomp
          _ = 1 := by
                rw [_root_.Polynomial.eval₂_at_apply]
                have hscalar :
                    _root_.Polynomial.eval (_root_.LIDT.MIPStarRE.LDT.decodeScalar (xs i))
                      (Lagrange.basis σ (fun j => _root_.LIDT.MIPStarRE.LDT.decodeScalar (xs j)) i) = 1 := by
                  simpa [v] using Lagrange.eval_basis_self hvinj hi
                change MvPolynomial.C
                    (_root_.Polynomial.eval (_root_.LIDT.MIPStarRE.LDT.decodeScalar (xs i))
                      (Lagrange.basis σ (fun j => _root_.LIDT.MIPStarRE.LDT.decodeScalar (xs j)) i)) =
                  (1 : _root_.LIDT.MIPStarRE.LDT.PolynomialModel params)
                rw [hscalar]
                simp
    rw [hLi, hslice]
    simp [_root_.LIDT.MIPStarRE.LDT.Pasting.extractSlicePoly]
  · intro j hj hji
    have hji' : j.1 ≠ i := by
      intro hEq
      apply hji
      exact Subtype.ext hEq
    simp_rw [map_mul]
    have hslice :
        MvPolynomial.eval₂Hom MvPolynomial.C
          (_root_.LIDT.MIPStarRE.LDT.Polynomial.restrictAtHeightCoordinateMap params (xs i))
          (MvPolynomial.rename (_root_.LIDT.MIPStarRE.LDT.embedCoord params) (_root_.LIDT.MIPStarRE.LDT.Pasting.extractSlicePoly gs j.1 (hσsubset j.2)).poly) =
          (_root_.LIDT.MIPStarRE.LDT.Pasting.extractSlicePoly gs j.1 (hσsubset j.2)).poly := by
      rw [MvPolynomial.eval₂Hom_rename, MvPolynomial.eval₂Hom_C_eq_bind₁]
      have hmap :
          _root_.LIDT.MIPStarRE.LDT.Polynomial.restrictAtHeightCoordinateMap params (xs i) ∘ _root_.LIDT.MIPStarRE.LDT.embedCoord params =
            MvPolynomial.X := by
        funext m
        simp [Function.comp, _root_.LIDT.MIPStarRE.LDT.Polynomial.restrictAtHeightCoordinateMap, _root_.LIDT.MIPStarRE.LDT.embedCoord]
      rw [hmap, MvPolynomial.bind₁_X_left]
      rfl
    have hLi :
        MvPolynomial.eval₂Hom MvPolynomial.C
          (_root_.LIDT.MIPStarRE.LDT.Polynomial.restrictAtHeightCoordinateMap params (xs i))
          ((_root_.Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X (_root_.LIDT.MIPStarRE.LDT.lastCoord params))
            (Lagrange.basis σ (fun j' : Fin k => _root_.LIDT.MIPStarRE.LDT.decodeScalar (xs j')) j.1))) = 0 := by
      calc
        MvPolynomial.eval₂Hom MvPolynomial.C
            (_root_.LIDT.MIPStarRE.LDT.Polynomial.restrictAtHeightCoordinateMap params (xs i))
            (_root_.Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X (_root_.LIDT.MIPStarRE.LDT.lastCoord params))
              (Lagrange.basis σ (fun j' : Fin k => _root_.LIDT.MIPStarRE.LDT.decodeScalar (xs j')) j.1))
          = _root_.Polynomial.eval₂
              (((MvPolynomial.eval₂Hom MvPolynomial.C
                  (_root_.LIDT.MIPStarRE.LDT.Polynomial.restrictAtHeightCoordinateMap params (xs i))).comp
                MvPolynomial.C))
              (MvPolynomial.eval₂Hom MvPolynomial.C
                (_root_.LIDT.MIPStarRE.LDT.Polynomial.restrictAtHeightCoordinateMap params (xs i))
                (MvPolynomial.X (_root_.LIDT.MIPStarRE.LDT.lastCoord params)))
              (Lagrange.basis σ (fun j' : Fin k => _root_.LIDT.MIPStarRE.LDT.decodeScalar (xs j')) j.1) := by
                simpa using (_root_.Polynomial.hom_eval₂
                  (p := Lagrange.basis σ (fun j' : Fin k => _root_.LIDT.MIPStarRE.LDT.decodeScalar (xs j')) j.1)
                  (f := MvPolynomial.C)
                  (g := MvPolynomial.eval₂Hom MvPolynomial.C
                    (_root_.LIDT.MIPStarRE.LDT.Polynomial.restrictAtHeightCoordinateMap params (xs i)))
                  (x := MvPolynomial.X (_root_.LIDT.MIPStarRE.LDT.lastCoord params)))
        _ = _root_.Polynomial.eval₂ MvPolynomial.C (MvPolynomial.C (_root_.LIDT.MIPStarRE.LDT.decodeScalar (xs i)))
              (Lagrange.basis σ (fun j' : Fin k => _root_.LIDT.MIPStarRE.LDT.decodeScalar (xs j')) j.1) := by
                calc
                  _root_.Polynomial.eval₂
                      ((MvPolynomial.eval₂Hom MvPolynomial.C
                          (_root_.LIDT.MIPStarRE.LDT.Polynomial.restrictAtHeightCoordinateMap params (xs i))).comp
                        MvPolynomial.C)
                      ((MvPolynomial.eval₂Hom MvPolynomial.C
                          (_root_.LIDT.MIPStarRE.LDT.Polynomial.restrictAtHeightCoordinateMap params (xs i)))
                        (MvPolynomial.X (_root_.LIDT.MIPStarRE.LDT.lastCoord params)))
                      (Lagrange.basis σ (fun j' : Fin k => _root_.LIDT.MIPStarRE.LDT.decodeScalar (xs j')) j.1)
                      = _root_.Polynomial.eval₂
                          ((MvPolynomial.eval₂Hom MvPolynomial.C
                              (_root_.LIDT.MIPStarRE.LDT.Polynomial.restrictAtHeightCoordinateMap params (xs i))).comp
                            MvPolynomial.C)
                          (MvPolynomial.C (_root_.LIDT.MIPStarRE.LDT.decodeScalar (xs i)))
                          (Lagrange.basis σ (fun j' : Fin k => _root_.LIDT.MIPStarRE.LDT.decodeScalar (xs j')) j.1) := by
                            simpa using congrArg
                              (fun x =>
                                _root_.Polynomial.eval₂
                                  ((MvPolynomial.eval₂Hom MvPolynomial.C
                                      (_root_.LIDT.MIPStarRE.LDT.Polynomial.restrictAtHeightCoordinateMap params (xs i))).comp
                                    MvPolynomial.C)
                                  x (Lagrange.basis σ (fun j' : Fin k => _root_.LIDT.MIPStarRE.LDT.decodeScalar (xs j')) j.1))
                              hx
                  _ = _root_.Polynomial.eval₂ MvPolynomial.C (MvPolynomial.C (_root_.LIDT.MIPStarRE.LDT.decodeScalar (xs i)))
                        (Lagrange.basis σ (fun j' : Fin k => _root_.LIDT.MIPStarRE.LDT.decodeScalar (xs j')) j.1) := by
                          simpa [MvPolynomial.eval₂Hom] using congrArg
                            (fun F =>
                              _root_.Polynomial.eval₂ F (MvPolynomial.C (_root_.LIDT.MIPStarRE.LDT.decodeScalar (xs i)))
                                (Lagrange.basis σ (fun j' : Fin k => _root_.LIDT.MIPStarRE.LDT.decodeScalar (xs j')) j.1))
                            hcomp
        _ = 0 := by
              have hbasis :
                  (Lagrange.basis σ (fun j' : Fin k => _root_.LIDT.MIPStarRE.LDT.decodeScalar (xs j')) j.1).eval
                    (_root_.LIDT.MIPStarRE.LDT.decodeScalar (xs i)) = 0 := by
                simpa using
                  (Lagrange.eval_basis_of_ne
                    (s := σ) (v := fun j' : Fin k => _root_.LIDT.MIPStarRE.LDT.decodeScalar (xs j'))
                    (i := j.1) (j := i) hji' hi)
              rw [_root_.Polynomial.eval₂_at_apply]
              have hscalar :
                  _root_.Polynomial.eval (_root_.LIDT.MIPStarRE.LDT.decodeScalar (xs i))
                    (Lagrange.basis σ (fun j' => _root_.LIDT.MIPStarRE.LDT.decodeScalar (xs j')) j.1) = 0 := by
                simpa [v] using hbasis
              change MvPolynomial.C
                  (_root_.Polynomial.eval (_root_.LIDT.MIPStarRE.LDT.decodeScalar (xs i))
                    (Lagrange.basis σ (fun j' => _root_.LIDT.MIPStarRE.LDT.decodeScalar (xs j')) j.1)) =
                (0 : _root_.LIDT.MIPStarRE.LDT.PolynomialModel params)
              rw [hscalar]
              simp
    rw [hLi, hslice]
    simp
  · intro hnot
    exact (hnot (by simp : ((⟨i, hi⟩ : {x // x ∈ σ}) ∈ σ.attach))).elim
