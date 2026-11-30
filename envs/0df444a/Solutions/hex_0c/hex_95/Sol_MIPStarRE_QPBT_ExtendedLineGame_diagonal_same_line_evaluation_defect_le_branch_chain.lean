-- Prove2me | solution 1 for MIPStarRE.QPBT.ExtendedLineGame.diagonal_same_line_evaluation_defect_le_branch_chain
-- status  : ACCEPTED   (prove)
-- author  : @Dengnifer
-- created : 2026-10-28T02:18:01.623159+00:00
-- url     : https://prove2.me/submissions/12802f60-55bf-46af-928f-055f706d8698

-- Generated proof for MIPStarRE.QPBT.ExtendedLineGame.diagonal_same_line_evaluation_defect_le_branch_chain.
import Definitions.hex_34.hex_ec.Def_LIDT_MIPStarRE_LDT_Basic_AxisParallelLine
import Definitions.hex_2e.hex_d7.Def_LIDT_MIPStarRE_LDT_Basic_DiagonalLine
import Definitions.hex_b8.hex_85.Def_LIDT_MIPStarRE_LDT_Basic_Distribution
import Definitions.hex_20.hex_c0.Def_LIDT_MIPStarRE_LDT_Basic_DistributionAvg
import Definitions.hex_b0.hex_4d.Def_LIDT_MIPStarRE_LDT_Basic_LinePolynomials
import Definitions.hex_3e.hex_8c.Def_LIDT_MIPStarRE_LDT_Basic_LowDegreePolynomial
import Definitions.hex_17.hex_1a.Def_LIDT_MIPStarRE_LDT_Basic_OpFamily
import Definitions.hex_a3.hex_4d.Def_LIDT_MIPStarRE_LDT_Basic_ParametersBase
import Definitions.hex_15.hex_b4.Def_LIDT_MIPStarRE_LDT_Basic_ParametersFiniteAnswers
import Definitions.hex_54.hex_25.Def_LIDT_MIPStarRE_LDT_Basic_QuantumState
import Definitions.hex_b4.hex_4e.Def_LIDT_MIPStarRE_LDT_CommutativityPoints_Defs
import Definitions.hex_73.hex_c7.Def_LIDT_MIPStarRE_LDT_ExpansionHypercubeGraph_Defs_Core
import Definitions.hex_a4.hex_6f.Def_LIDT_MIPStarRE_LDT_GlobalVariance_Defs_Core
import Definitions.hex_ff.hex_c2.Def_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_Defs
import Definitions.hex_d2.hex_59.Def_LIDT_MIPStarRE_LDT_Pasting_Defs_Families
import Definitions.hex_15.hex_1b.Def_LIDT_MIPStarRE_LDT_Pasting_Defs_Interpolation
import Definitions.hex_42.hex_fd.Def_LIDT_MIPStarRE_LDT_Tactic_AvgCongr
import Definitions.hex_8a.hex_1f.Def_LIDT_MIPStarRE_LDT_Test_StrategyCore
import Definitions.hex_f9.hex_2d.Def_LIDT_MIPStarRE_Quantum_FiniteMatrix_Basic
import Definitions.hex_c1.hex_e3.Def_LIDT_MIPStarRE_Quantum_Measurement
import Definitions.hex_60.hex_a0.Def_QPBT_QPBT_Algebra_FieldBasis
import Definitions.hex_c3.hex_a7.Def_QPBT_QPBT_Algebra_LowDegreeCode
import Definitions.hex_47.hex_17.Def_QPBT_QPBT_Combining_Defs
import Definitions.hex_15.hex_e3.Def_QPBT_QPBT_Combining_DirectLowDegree_Game
import Definitions.hex_4e.hex_28.Def_QPBT_QPBT_Combining_DirectLowDegree_GameValue
import Definitions.hex_b9.hex_d1.Def_QPBT_QPBT_Combining_DirectLowDegree_Geometry
import Definitions.hex_d2.hex_99.Def_QPBT_QPBT_Combining_ExtendedLineGame
import Definitions.hex_93.hex_5c.Def_QPBT_QPBT_Combining_ExtendedLineGame_EvaluatedLineComparison
import Definitions.hex_bf.hex_f0.Def_QPBT_QPBT_Combining_ExtendedLineGame_LinePointRejection
import Definitions.hex_49.hex_85.Def_QPBT_QPBT_Combining_Points
import Definitions.hex_1c.hex_af.Def_QPBT_QPBT_Combining_Witnesses
import Definitions.hex_13.hex_79.Def_QPBT_QPBT_Games_Consistency
import Definitions.hex_7c.hex_cf.Def_QPBT_QPBT_Games_Defs
import Definitions.hex_d5.hex_2c.Def_QPBT_QPBT_Games_DistanceTheorems_TensorSupport
import Definitions.hex_f4.hex_84.Def_QPBT_QPBT_Observables_Defs
import Definitions.hex_73.hex_75.Def_QPBT_QPBT_Observables_ExpandedDefs
import Definitions.hex_55.hex_df.Def_QPBT_QPBT_Test_LowDegreeGame
import Definitions.hex_16.hex_4a.Def_QPBT_QPBT_Test_PauliBasisTest
import Mathlib
import Mathlib.Analysis.MeanInequalitiesPow
import Theorems.hex_e7.hex_8e.Thm_LIDT_MIPStarRE_Quantum_Measurement_postprocess_comp
import Theorems.hex_10.hex_48.Thm_MIPStarRE_QPBT_ExtendedLineGame_diagonal_completed_defect_eq_read_defect
import Theorems.hex_86.hex_35.Thm_MIPStarRE_QPBT_ExtendedLineGame_dline_point_rejection_eq_completedLinePointDefect
import Theorems.hex_f8.hex_55.Thm_MIPStarRE_QPBT_ExtendedLineGame_point_branch_rejection_eq_consistencyDefect
import Theorems.hex_27.hex_57.Thm_MIPStarRE_QPBT_ExtendedLineGame_point_dline_rejection_eq_completedLinePointDefect
import Theorems.hex_9c.hex_fd.Thm_MIPStarRE_QPBT_ExtendedLineGame_reversed_diagonal_completed_defect_eq_read_defect
import Theorems.hex_c4.hex_25.Thm_MIPStarRE_QPBT_consistencyDefect_congr
import Theorems.hex_57.hex_11.Thm_MIPStarRE_QPBT_consistencyDefect_trans_le

namespace LIDT.MIPStarRE.LDT
end LIDT.MIPStarRE.LDT
namespace LIDT.MIPStarRE.Quantum
end LIDT.MIPStarRE.Quantum
namespace MIPStarRE.QPBT
end MIPStarRE.QPBT
namespace MIPStarRE.QPBT.ExtendedLineGame
end MIPStarRE.QPBT.ExtendedLineGame
namespace MIPStarRE.QPBT.ProjectiveSetting
end MIPStarRE.QPBT.ProjectiveSetting

/- Source helpers from QPBT/Combining/ExtendedLineGame/PointPointRejection.lean. -/
/-!
# Point/point rejection for the extended direct game

This module bounds the point-agreement branch of the directly indexed
low-degree strategy by the self-consistency error of the supplied joint point
measurements.  The common extended point is transported by one coordinate
equivalence to the jointly uniform tuple `(x, z, alpha, beta)` before the
scalar coarse-graining is applied.

This is a formalization-only auxiliary for the supplied-witness route in the
proof of `lem:qld-4-7`; it does not construct the point witness or establish
the complete passing-value estimate.

## References

- `references/qpbt-paper/14_analysis_of_the_pauli_basis_test.tex:689-709`
- `references/qpbt-paper/14_analysis_of_the_pauli_basis_test.tex:1279-1288`
- `references/qpbt-paper/06_nonlocal_games_and_mipstar.tex:295-311`
- Issue Dengnifer/MIPStarRE-QPBT-bak#313.
-/

@[expose] public section

open scoped BigOperators MatrixOrder ComplexOrder

set_option synthInstance.maxSize 400

namespace MIPStarRE.QPBT

open LIDT.MIPStarRE.LDT hiding Measurement
open LIDT.MIPStarRE.Quantum
open ProjectiveSetting

noncomputable section

namespace ExtendedLineGame

variable {P : _root_.MIPStarRE.QPBT.AdmissibleParams} {epsilon deltaQ deltaL : ℝ}
variable {setting : _root_.MIPStarRE.QPBT.ProjectiveSetting P epsilon}
variable {points : _root_.MIPStarRE.QPBT.CombinedPointsWitness setting deltaQ}

















/-- The completed point read of the direct-game answer measurement is the
corresponding scalar coarse-graining of the supplied joint point measurement. -/
theorem point_read_effect
    (lines : _root_.MIPStarRE.QPBT.ExtendedLinesWitness setting points deltaL) (side : _root_.MIPStarRE.QPBT.PlayerSide)
    (sample : _root_.MIPStarRE.QPBT.DirectLdSpace P.extendedDirectLd) (answer : Option (_root_.MIPStarRE.QPBT.PauliScalar P)) :
    (((_root_.MIPStarRE.QPBT.ExtendedLineGame.answerMeasurement lines side
        (.point, _root_.MIPStarRE.QPBT.directLdMap P.extendedDirectLd .point sample)).postprocess
      _root_.MIPStarRE.QPBT.ExtendedLineGame.pointGameRead).effect answer) =
      ((points.Q side
        (_root_.MIPStarRE.QPBT.projX (_root_.MIPStarRE.QPBT.directPointToPauli P sample.point))
        (_root_.MIPStarRE.QPBT.projZ (_root_.MIPStarRE.QPBT.directPointToPauli P sample.point))).postprocess fun values =>
          some (_root_.MIPStarRE.QPBT.directPointToPauli P sample.point (_root_.MIPStarRE.QPBT.alphaVar P.m) * values.1 +
            _root_.MIPStarRE.QPBT.directPointToPauli P sample.point (_root_.MIPStarRE.QPBT.betaVar P.m) * values.2)).effect answer := by
  classical
  unfold _root_.MIPStarRE.QPBT.ExtendedLineGame.answerMeasurement _root_.MIPStarRE.QPBT.CombinedPointsWitness.extendedQ
  rw [_root_.LIDT.MIPStarRE.Quantum.Measurement.postprocess_comp,
    _root_.LIDT.MIPStarRE.Quantum.Measurement.postprocess_comp]
  rfl





end ExtendedLineGame

end

end MIPStarRE.QPBT

/- Source helpers from QPBT/Combining/ExtendedLineGame/EvaluatedLineComparison.lean. -/
/-!
# Completed same-line evaluation comparison

This module compares Alice's and Bob's completed axis-line or diagonal-line
readouts through the corresponding point readouts. The comparison uses the
consistency triangle on the common direct-game sample and then applies the
already proved mixed and point/point branch bounds.

The readouts take values in `Option (PauliScalar P)`. Agreement on `none`, in
particular for zero directions, is not an equality of parameter evaluations;
no coefficient-collision conclusion is asserted here.

## References

- `references/qpbt-paper/14_analysis_of_the_pauli_basis_test.tex:1279-1288`
- `references/qpbt-paper/06_nonlocal_games_and_mipstar.tex:389-401`
- Blueprint `lem:qld-4-7`.
- Issue Dengnifer/MIPStarRE-QPBT-bak#321.
-/

@[expose] public section

open scoped BigOperators MatrixOrder ComplexOrder

namespace MIPStarRE.QPBT

open LIDT.MIPStarRE.LDT hiding Measurement
open LIDT.MIPStarRE.Quantum

noncomputable section

namespace ExtendedLineGame

variable {P : _root_.MIPStarRE.QPBT.AdmissibleParams} {epsilon deltaQ deltaL : ℝ}
variable {setting : _root_.MIPStarRE.QPBT.ProjectiveSetting P epsilon}
variable {points : _root_.MIPStarRE.QPBT.CombinedPointsWitness setting deltaQ}

/-- A uniform consistency defect whose integrand uses only the first
coordinate of a product equivalence has the corresponding uniform marginal. -/
private theorem consistencyDefect_uniform_equiv_fst
    {Gamma X Y Alpha I : Type*}
    [Fintype Gamma] [DecidableEq Gamma] [Nonempty Gamma]
    [Fintype X] [DecidableEq X] [Nonempty X]
    [Finite Y] [Nonempty Y]
    [Fintype Alpha] [DecidableEq Alpha]
    [Fintype I] [DecidableEq I]
    (e : Gamma ≃ X × Y) (A B : X → Alpha → _root_.LIDT.MIPStarRE.Quantum.Op I)
    (psi : EuclideanSpace ℂ I) :
    _root_.MIPStarRE.QPBT.consistencyDefect (_root_.LIDT.MIPStarRE.LDT.uniformDistribution Gamma)
        (fun sample answer => A (e sample).1 answer)
        (fun sample answer => B (e sample).1 answer) psi =
      _root_.MIPStarRE.QPBT.consistencyDefect (_root_.LIDT.MIPStarRE.LDT.uniformDistribution X) A B psi := by
  unfold _root_.MIPStarRE.QPBT.consistencyDefect
  let f : X → ℝ := fun x =>
    ∑ a : Alpha, ∑ b : Alpha,
      if a = b then 0 else
        (inner ℂ psi ((EuclideanSpace.equiv I ℂ).symm
          ((A x a * B x b).mulVec psi))).re
  change _root_.LIDT.MIPStarRE.LDT.avgOver (_root_.LIDT.MIPStarRE.LDT.uniformDistribution Gamma) (fun sample => f (e sample).1) =
    _root_.LIDT.MIPStarRE.LDT.avgOver (_root_.LIDT.MIPStarRE.LDT.uniformDistribution X) f
  exact _root_.LIDT.MIPStarRE.LDT.avgOver_uniform_equiv_fst e f





/-- The point/point read defect is unchanged when the jointly uniform direct
sample's unused index and direction are retained. -/
private theorem point_read_defect_on_direct_samples_eq_rejection
    (lines : _root_.MIPStarRE.QPBT.ExtendedLinesWitness setting points deltaL) :
    _root_.MIPStarRE.QPBT.consistencyDefect (_root_.LIDT.MIPStarRE.LDT.uniformDistribution (_root_.MIPStarRE.QPBT.DirectLdSpace P.extendedDirectLd))
        (fun sample answer => _root_.MIPStarRE.QPBT.heteroKron
          (((_root_.MIPStarRE.QPBT.ExtendedLineGame.answerMeasurement lines .alice
            (.point, _root_.MIPStarRE.QPBT.directLdMap P.extendedDirectLd .point sample)).postprocess
              _root_.MIPStarRE.QPBT.ExtendedLineGame.pointGameRead).effect answer) 1)
        (fun sample answer => _root_.MIPStarRE.QPBT.heteroKron 1
          (((_root_.MIPStarRE.QPBT.ExtendedLineGame.answerMeasurement lines .bob
            (.point, _root_.MIPStarRE.QPBT.directLdMap P.extendedDirectLd .point sample)).postprocess
              _root_.MIPStarRE.QPBT.ExtendedLineGame.pointGameRead).effect answer))
        (_root_.MIPStarRE.QPBT.ExtendedLineGame.pairState setting) =
      _root_.MIPStarRE.QPBT.directLdBranchRejectionProbability P.extendedDirectLd (_root_.MIPStarRE.QPBT.ExtendedLineGame.strategy lines)
        (.point, .point) := by
  rw [_root_.MIPStarRE.QPBT.ExtendedLineGame.point_branch_rejection_eq_consistencyDefect lines]
  calc
    _ = _root_.MIPStarRE.QPBT.consistencyDefect (_root_.LIDT.MIPStarRE.LDT.uniformDistribution (_root_.MIPStarRE.QPBT.DirectLdSpace P.extendedDirectLd))
        (fun sample answer => _root_.MIPStarRE.QPBT.heteroKron
          (((points.Q .alice
            (_root_.MIPStarRE.QPBT.projX (_root_.MIPStarRE.QPBT.directPointToPauli P sample.point))
            (_root_.MIPStarRE.QPBT.projZ (_root_.MIPStarRE.QPBT.directPointToPauli P sample.point))).postprocess fun values =>
              some (_root_.MIPStarRE.QPBT.directPointToPauli P sample.point (_root_.MIPStarRE.QPBT.alphaVar P.m) * values.1 +
                _root_.MIPStarRE.QPBT.directPointToPauli P sample.point (_root_.MIPStarRE.QPBT.betaVar P.m) * values.2)).effect answer) 1)
        (fun sample answer => _root_.MIPStarRE.QPBT.heteroKron 1
          (((points.Q .bob
            (_root_.MIPStarRE.QPBT.projX (_root_.MIPStarRE.QPBT.directPointToPauli P sample.point))
            (_root_.MIPStarRE.QPBT.projZ (_root_.MIPStarRE.QPBT.directPointToPauli P sample.point))).postprocess fun values =>
              some (_root_.MIPStarRE.QPBT.directPointToPauli P sample.point (_root_.MIPStarRE.QPBT.alphaVar P.m) * values.1 +
                _root_.MIPStarRE.QPBT.directPointToPauli P sample.point (_root_.MIPStarRE.QPBT.betaVar P.m) * values.2)).effect answer))
        (_root_.MIPStarRE.QPBT.ExtendedLineGame.pairState setting) := by
      apply _root_.MIPStarRE.QPBT.consistencyDefect_congr <;> intro sample answer
      · rw [_root_.MIPStarRE.QPBT.ExtendedLineGame.point_read_effect lines .alice]
      · rw [_root_.MIPStarRE.QPBT.ExtendedLineGame.point_read_effect lines .bob]
    _ = _root_.MIPStarRE.QPBT.consistencyDefect (_root_.LIDT.MIPStarRE.LDT.uniformDistribution
          (Fin P.extendedDirectLd.m → _root_.MIPStarRE.QPBT.DirectScalarQ P.extendedDirectLd))
        (fun point answer => _root_.MIPStarRE.QPBT.heteroKron
          (((points.Q .alice
            (_root_.MIPStarRE.QPBT.projX (_root_.MIPStarRE.QPBT.directPointToPauli P point))
            (_root_.MIPStarRE.QPBT.projZ (_root_.MIPStarRE.QPBT.directPointToPauli P point))).postprocess fun values =>
              some (_root_.MIPStarRE.QPBT.directPointToPauli P point (_root_.MIPStarRE.QPBT.alphaVar P.m) * values.1 +
                _root_.MIPStarRE.QPBT.directPointToPauli P point (_root_.MIPStarRE.QPBT.betaVar P.m) * values.2)).effect answer) 1)
        (fun point answer => _root_.MIPStarRE.QPBT.heteroKron 1
          (((points.Q .bob
            (_root_.MIPStarRE.QPBT.projX (_root_.MIPStarRE.QPBT.directPointToPauli P point))
            (_root_.MIPStarRE.QPBT.projZ (_root_.MIPStarRE.QPBT.directPointToPauli P point))).postprocess fun values =>
              some (_root_.MIPStarRE.QPBT.directPointToPauli P point (_root_.MIPStarRE.QPBT.alphaVar P.m) * values.1 +
                _root_.MIPStarRE.QPBT.directPointToPauli P point (_root_.MIPStarRE.QPBT.betaVar P.m) * values.2)).effect answer))
        (_root_.MIPStarRE.QPBT.ExtendedLineGame.pairState setting) := by
      exact consistencyDefect_uniform_equiv_fst
        (Gamma := _root_.MIPStarRE.QPBT.DirectLdSpace P.extendedDirectLd)
        (X := Fin P.extendedDirectLd.m → _root_.MIPStarRE.QPBT.DirectScalarQ P.extendedDirectLd)
        (Y := Fin P.extendedDirectLd.m ×
          (Fin P.extendedDirectLd.m → _root_.MIPStarRE.QPBT.DirectScalarQ P.extendedDirectLd))
        (Alpha := Option (_root_.MIPStarRE.QPBT.PauliScalar P))
        (I := setting.ExpandedLocalSpace .alice × setting.ExpandedLocalSpace .bob)
        (_root_.MIPStarRE.QPBT.directLdSpacePointEquiv P.extendedDirectLd)
        (fun point answer => _root_.MIPStarRE.QPBT.heteroKron
          (((points.Q .alice
            (_root_.MIPStarRE.QPBT.projX (_root_.MIPStarRE.QPBT.directPointToPauli P point))
            (_root_.MIPStarRE.QPBT.projZ (_root_.MIPStarRE.QPBT.directPointToPauli P point))).postprocess fun values =>
              some (_root_.MIPStarRE.QPBT.directPointToPauli P point (_root_.MIPStarRE.QPBT.alphaVar P.m) * values.1 +
                _root_.MIPStarRE.QPBT.directPointToPauli P point (_root_.MIPStarRE.QPBT.betaVar P.m) * values.2)).effect answer) 1)
        (fun point answer => _root_.MIPStarRE.QPBT.heteroKron 1
          (((points.Q .bob
            (_root_.MIPStarRE.QPBT.projX (_root_.MIPStarRE.QPBT.directPointToPauli P point))
            (_root_.MIPStarRE.QPBT.projZ (_root_.MIPStarRE.QPBT.directPointToPauli P point))).postprocess fun values =>
              some (_root_.MIPStarRE.QPBT.directPointToPauli P point (_root_.MIPStarRE.QPBT.alphaVar P.m) * values.1 +
                _root_.MIPStarRE.QPBT.directPointToPauli P point (_root_.MIPStarRE.QPBT.betaVar P.m) * values.2)).effect answer))
        (_root_.MIPStarRE.QPBT.ExtendedLineGame.pairState setting)









end ExtendedLineGame

end

end MIPStarRE.QPBT

/-!
# Completed same-line evaluation comparison

This module compares Alice's and Bob's completed axis-line or diagonal-line
readouts through the corresponding point readouts. The comparison uses the
consistency triangle on the common direct-game sample and then applies the
already proved mixed and point/point branch bounds.

The readouts take values in `Option (PauliScalar P)`. Agreement on `none`, in
particular for zero directions, is not an equality of parameter evaluations;
no coefficient-collision conclusion is asserted here.

## References

- `references/qpbt-paper/14_analysis_of_the_pauli_basis_test.tex:1279-1288`
- `references/qpbt-paper/06_nonlocal_games_and_mipstar.tex:389-401`
- Blueprint `lem:qld-4-7`.
- Issue Dengnifer/MIPStarRE-QPBT-bak#321.
-/



open scoped BigOperators MatrixOrder ComplexOrder

open MIPStarRE.QPBT

open LIDT.MIPStarRE.LDT hiding Measurement
open LIDT.MIPStarRE.Quantum



open MIPStarRE.QPBT.ExtendedLineGame

variable {P : _root_.MIPStarRE.QPBT.AdmissibleParams} {epsilon deltaQ deltaL : ℝ}
variable {setting : _root_.MIPStarRE.QPBT.ProjectiveSetting P epsilon}
variable {points : _root_.MIPStarRE.QPBT.CombinedPointsWitness setting deltaQ}

theorem solution
    (lines : _root_.MIPStarRE.QPBT.ExtendedLinesWitness setting points deltaL) :
    _root_.MIPStarRE.QPBT.ExtendedLineGame.diagonalSameLineEvaluationDefect lines ≤
      _root_.MIPStarRE.QPBT.directLdBranchRejectionProbability P.extendedDirectLd (_root_.MIPStarRE.QPBT.ExtendedLineGame.strategy lines)
          (.dline, .point) +
        2 * Real.sqrt
          (_root_.MIPStarRE.QPBT.directLdBranchRejectionProbability P.extendedDirectLd (_root_.MIPStarRE.QPBT.ExtendedLineGame.strategy lines)
              (.point, .point) +
            _root_.MIPStarRE.QPBT.directLdBranchRejectionProbability P.extendedDirectLd (_root_.MIPStarRE.QPBT.ExtendedLineGame.strategy lines)
              (.point, .dline)) := by
  let μ := _root_.LIDT.MIPStarRE.LDT.uniformDistribution (_root_.MIPStarRE.QPBT.DirectLdSpace P.extendedDirectLd)
  let A : _root_.MIPStarRE.QPBT.DirectLdSpace P.extendedDirectLd →
      _root_.LIDT.MIPStarRE.Quantum.Measurement (Option (_root_.MIPStarRE.QPBT.PauliScalar P))
        (setting.ExpandedLocalSpace .alice × setting.ExpandedLocalSpace .bob) :=
    fun sample => _root_.MIPStarRE.QPBT.DistanceCalculus.leftPlacedMeasurement
      (ιB := setting.ExpandedLocalSpace .bob)
      ((_root_.MIPStarRE.QPBT.ExtendedLineGame.answerMeasurement lines .alice
        (.dline, _root_.MIPStarRE.QPBT.directLdMap P.extendedDirectLd .dline sample)).postprocess
          (_root_.MIPStarRE.QPBT.ExtendedLineGame.diagonalGameRead sample))
  let B : _root_.MIPStarRE.QPBT.DirectLdSpace P.extendedDirectLd →
      _root_.LIDT.MIPStarRE.Quantum.Measurement (Option (_root_.MIPStarRE.QPBT.PauliScalar P))
        (setting.ExpandedLocalSpace .alice × setting.ExpandedLocalSpace .bob) :=
    fun sample => _root_.MIPStarRE.QPBT.DistanceCalculus.rightPlacedMeasurement
      (ιA := setting.ExpandedLocalSpace .alice)
      ((_root_.MIPStarRE.QPBT.ExtendedLineGame.answerMeasurement lines .bob
        (.point, _root_.MIPStarRE.QPBT.directLdMap P.extendedDirectLd .point sample)).postprocess _root_.MIPStarRE.QPBT.ExtendedLineGame.pointGameRead)
  let C : _root_.MIPStarRE.QPBT.DirectLdSpace P.extendedDirectLd →
      _root_.LIDT.MIPStarRE.Quantum.Measurement (Option (_root_.MIPStarRE.QPBT.PauliScalar P))
        (setting.ExpandedLocalSpace .alice × setting.ExpandedLocalSpace .bob) :=
    fun sample => _root_.MIPStarRE.QPBT.DistanceCalculus.leftPlacedMeasurement
      (ιB := setting.ExpandedLocalSpace .bob)
      ((_root_.MIPStarRE.QPBT.ExtendedLineGame.answerMeasurement lines .alice
        (.point, _root_.MIPStarRE.QPBT.directLdMap P.extendedDirectLd .point sample)).postprocess _root_.MIPStarRE.QPBT.ExtendedLineGame.pointGameRead)
  let D : _root_.MIPStarRE.QPBT.DirectLdSpace P.extendedDirectLd →
      _root_.LIDT.MIPStarRE.Quantum.Measurement (Option (_root_.MIPStarRE.QPBT.PauliScalar P))
        (setting.ExpandedLocalSpace .alice × setting.ExpandedLocalSpace .bob) :=
    fun sample => _root_.MIPStarRE.QPBT.DistanceCalculus.rightPlacedMeasurement
      (ιA := setting.ExpandedLocalSpace .alice)
      ((_root_.MIPStarRE.QPBT.ExtendedLineGame.answerMeasurement lines .bob
        (.dline, _root_.MIPStarRE.QPBT.directLdMap P.extendedDirectLd .dline sample)).postprocess
          (_root_.MIPStarRE.QPBT.ExtendedLineGame.diagonalGameRead sample))
  have hAB : _root_.MIPStarRE.QPBT.consistencyDefect μ (fun sample answer => (A sample).effect answer)
      (fun sample answer => (B sample).effect answer) (_root_.MIPStarRE.QPBT.ExtendedLineGame.pairState setting) ≤
      _root_.MIPStarRE.QPBT.directLdBranchRejectionProbability P.extendedDirectLd (_root_.MIPStarRE.QPBT.ExtendedLineGame.strategy lines)
        (.dline, .point) := by
    change _root_.MIPStarRE.QPBT.consistencyDefect μ
      (fun sample answer => _root_.MIPStarRE.QPBT.heteroKron
        (((_root_.MIPStarRE.QPBT.ExtendedLineGame.answerMeasurement lines .alice
          (.dline, _root_.MIPStarRE.QPBT.directLdMap P.extendedDirectLd .dline sample)).postprocess
            (_root_.MIPStarRE.QPBT.ExtendedLineGame.diagonalGameRead sample)).effect answer) 1)
      (fun sample answer => _root_.MIPStarRE.QPBT.heteroKron 1
        (((_root_.MIPStarRE.QPBT.ExtendedLineGame.answerMeasurement lines .bob
          (.point, _root_.MIPStarRE.QPBT.directLdMap P.extendedDirectLd .point sample)).postprocess
            _root_.MIPStarRE.QPBT.ExtendedLineGame.pointGameRead).effect answer)) (_root_.MIPStarRE.QPBT.ExtendedLineGame.pairState setting) ≤ _
    rw [← _root_.MIPStarRE.QPBT.ExtendedLineGame.diagonal_completed_defect_eq_read_defect lines,
      ← _root_.MIPStarRE.QPBT.ExtendedLineGame.dline_point_rejection_eq_completedLinePointDefect lines]
  have hCB : _root_.MIPStarRE.QPBT.consistencyDefect μ (fun sample answer => (C sample).effect answer)
      (fun sample answer => (B sample).effect answer) (_root_.MIPStarRE.QPBT.ExtendedLineGame.pairState setting) ≤
      _root_.MIPStarRE.QPBT.directLdBranchRejectionProbability P.extendedDirectLd (_root_.MIPStarRE.QPBT.ExtendedLineGame.strategy lines)
        (.point, .point) := by
    change _root_.MIPStarRE.QPBT.consistencyDefect μ
      (fun sample answer => _root_.MIPStarRE.QPBT.heteroKron
        (((_root_.MIPStarRE.QPBT.ExtendedLineGame.answerMeasurement lines .alice
          (.point, _root_.MIPStarRE.QPBT.directLdMap P.extendedDirectLd .point sample)).postprocess
            _root_.MIPStarRE.QPBT.ExtendedLineGame.pointGameRead).effect answer) 1)
      (fun sample answer => _root_.MIPStarRE.QPBT.heteroKron 1
        (((_root_.MIPStarRE.QPBT.ExtendedLineGame.answerMeasurement lines .bob
          (.point, _root_.MIPStarRE.QPBT.directLdMap P.extendedDirectLd .point sample)).postprocess
            _root_.MIPStarRE.QPBT.ExtendedLineGame.pointGameRead).effect answer)) (_root_.MIPStarRE.QPBT.ExtendedLineGame.pairState setting) ≤ _
    exact le_of_eq (point_read_defect_on_direct_samples_eq_rejection lines)
  have hCD : _root_.MIPStarRE.QPBT.consistencyDefect μ (fun sample answer => (C sample).effect answer)
      (fun sample answer => (D sample).effect answer) (_root_.MIPStarRE.QPBT.ExtendedLineGame.pairState setting) ≤
      _root_.MIPStarRE.QPBT.directLdBranchRejectionProbability P.extendedDirectLd (_root_.MIPStarRE.QPBT.ExtendedLineGame.strategy lines)
        (.point, .dline) := by
    change _root_.MIPStarRE.QPBT.consistencyDefect μ
      (fun sample answer => _root_.MIPStarRE.QPBT.heteroKron
        (((_root_.MIPStarRE.QPBT.ExtendedLineGame.answerMeasurement lines .alice
          (.point, _root_.MIPStarRE.QPBT.directLdMap P.extendedDirectLd .point sample)).postprocess
            _root_.MIPStarRE.QPBT.ExtendedLineGame.pointGameRead).effect answer) 1)
      (fun sample answer => _root_.MIPStarRE.QPBT.heteroKron 1
        (((_root_.MIPStarRE.QPBT.ExtendedLineGame.answerMeasurement lines .bob
          (.dline, _root_.MIPStarRE.QPBT.directLdMap P.extendedDirectLd .dline sample)).postprocess
            (_root_.MIPStarRE.QPBT.ExtendedLineGame.diagonalGameRead sample)).effect answer)) (_root_.MIPStarRE.QPBT.ExtendedLineGame.pairState setting) ≤ _
    rw [← _root_.MIPStarRE.QPBT.ExtendedLineGame.reversed_diagonal_completed_defect_eq_read_defect lines,
      ← _root_.MIPStarRE.QPBT.ExtendedLineGame.point_dline_rejection_eq_completedLinePointDefect lines]
  change _root_.MIPStarRE.QPBT.consistencyDefect μ (fun sample answer => (A sample).effect answer)
    (fun sample answer => (D sample).effect answer) (_root_.MIPStarRE.QPBT.ExtendedLineGame.pairState setting) ≤ _
  exact _root_.MIPStarRE.QPBT.consistencyDefect_trans_le μ A B C D (_root_.MIPStarRE.QPBT.ExtendedLineGame.pairState setting) _ _ _
    (_root_.LIDT.MIPStarRE.LDT.uniformDistribution_isProbability _) (_root_.MIPStarRE.QPBT.ExtendedLineGame.pairState_norm setting) hAB hCB hCD
