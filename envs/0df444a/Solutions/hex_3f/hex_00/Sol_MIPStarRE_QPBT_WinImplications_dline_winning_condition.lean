-- Prove2me | solution 1 for MIPStarRE.QPBT.WinImplications.dline_winning_condition
-- status  : ACCEPTED   (prove)
-- author  : @Dengnifer
-- created : 2026-10-28T00:37:05.733142+00:00
-- url     : https://prove2.me/submissions/91f060f1-80f2-4819-94fd-5d3830e468db

-- Generated proof for MIPStarRE.QPBT.WinImplications.dline_winning_condition.
import Definitions.hex_34.hex_ec.Def_LIDT_MIPStarRE_LDT_Basic_AxisParallelLine
import Definitions.hex_2e.hex_d7.Def_LIDT_MIPStarRE_LDT_Basic_DiagonalLine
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
import Definitions.hex_0c.hex_85.Def_QPBT_QPBT_Algebra_Coefficients
import Definitions.hex_60.hex_a0.Def_QPBT_QPBT_Algebra_FieldBasis
import Definitions.hex_5e.hex_c6.Def_QPBT_QPBT_Algebra_Lines
import Definitions.hex_90.hex_d1.Def_QPBT_QPBT_Algebra_Pauli
import Definitions.hex_f4.hex_84.Def_QPBT_QPBT_Observables_Defs
import Definitions.hex_30.hex_0b.Def_QPBT_QPBT_Observables_LineDefs
import Definitions.hex_8e.hex_e3.Def_QPBT_QPBT_Observables_WinImplications_LowDegree
import Definitions.hex_55.hex_df.Def_QPBT_QPBT_Test_LowDegreeGame
import Definitions.hex_bc.hex_62.Def_QPBT_QPBT_Test_MagicSquare
import Definitions.hex_16.hex_4a.Def_QPBT_QPBT_Test_PauliBasisTest
import Mathlib
import Theorems.hex_99.hex_74.Thm_MIPStarRE_QPBT_WinImplications_pauliCL_dline_eq

namespace LIDT.MIPStarRE.LDT
end LIDT.MIPStarRE.LDT
namespace LIDT.MIPStarRE.Quantum
end LIDT.MIPStarRE.Quantum
namespace MIPStarRE.QPBT
end MIPStarRE.QPBT
namespace MIPStarRE.QPBT.WinImplications
end MIPStarRE.QPBT.WinImplications

/- Source helpers from QPBT/Observables/WinImplications/LowDegree.lean. -/
attribute [local instance] _root_.MIPStarRE.QPBT.WinImplications.instDecidableRel_qPBT
attribute [local instance] _root_.MIPStarRE.QPBT.WinImplications.linePointFintypeCanonical
/-!
# Low-degree winning implications

This module proves the exact line-point and Pauli-basis consistency bounds.

## References

The line-point and Pauli-basis consistency theorems prove items 2 and 3
of `lem:qld-win-implications`
from `references/qpbt-paper/14_analysis_of_the_pauli_basis_test.tex:192-267`
and blueprint `lem:qld-win-implications` and `lem:qld-win-implications-obs`.
-/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace MIPStarRE.QPBT

open LIDT.MIPStarRE.LDT hiding Measurement
open LIDT.MIPStarRE.Quantum

noncomputable section

namespace WinImplications





















/-- The point conditioning map produces the typed point content. -/
theorem pauliCL_point_eq (P : _root_.MIPStarRE.QPBT.AdmissibleParams) (W : _root_.MIPStarRE.QPBT.PauliKind)
    (z : _root_.MIPStarRE.QPBT.PauliSpace P) :
    _root_.MIPStarRE.QPBT.pauliCL P (.point W) z =
      _root_.MIPStarRE.QPBT.ProjectiveSetting.contentOfPoint P W (_root_.MIPStarRE.QPBT.pauliToLd P W z).point := by
  funext i
  rcases i with ((((j | j) | u) | j) | u) | u <;> cases W <;> rfl



/-- Reading a typed point content recovers its point block. -/
theorem pauliPointBlock_contentOfPoint (P : _root_.MIPStarRE.QPBT.AdmissibleParams)
    (W : _root_.MIPStarRE.QPBT.PauliKind) (u : Fin P.m → _root_.MIPStarRE.QPBT.PauliScalar P) :
    _root_.MIPStarRE.QPBT.pauliPointBlock W (_root_.MIPStarRE.QPBT.ProjectiveSetting.contentOfPoint P W u) = u := by
  funext j
  cases W <;> rfl

/-- Reading a typed line content recovers its canonical base. -/
theorem pauliPointBlock_contentOfLine (P : _root_.MIPStarRE.QPBT.AdmissibleParams)
    (W : _root_.MIPStarRE.QPBT.PauliKind) (line : _root_.MIPStarRE.QPBT.LineDesc P.toLdParams) :
    _root_.MIPStarRE.QPBT.pauliPointBlock W (_root_.MIPStarRE.QPBT.ProjectiveSetting.contentOfLine P W line) = line.base := by
  funext j
  cases W <;> rfl



/-- Reading a typed line content recovers its geometric direction. -/
theorem pauliDirectionBlock_contentOfLine (P : _root_.MIPStarRE.QPBT.AdmissibleParams)
    (W : _root_.MIPStarRE.QPBT.PauliKind) (line : _root_.MIPStarRE.QPBT.LineDesc P.toLdParams)
    (hline : line.kind = .diagonal) :
    _root_.MIPStarRE.QPBT.pauliDirectionBlock (_root_.MIPStarRE.QPBT.ProjectiveSetting.contentOfLine P W line) = line.direction := by
  funext j
  cases line with
  | axis => simp [_root_.MIPStarRE.QPBT.LineDesc.kind] at hline
  | diagonal => cases W <;> rfl






























































end WinImplications

end

end MIPStarRE.QPBT

/-!
# Low-degree winning implications

This module proves the exact line-point and Pauli-basis consistency bounds.

## References

The line-point and Pauli-basis consistency theorems prove items 2 and 3
of `lem:qld-win-implications`
from `references/qpbt-paper/14_analysis_of_the_pauli_basis_test.tex:192-267`
and blueprint `lem:qld-win-implications` and `lem:qld-win-implications-obs`.
-/



open scoped BigOperators Matrix ComplexOrder

open MIPStarRE.QPBT

open LIDT.MIPStarRE.LDT hiding Measurement
open LIDT.MIPStarRE.Quantum



open MIPStarRE.QPBT.WinImplications
attribute [local instance] _root_.MIPStarRE.QPBT.WinImplications.instDecidableRel_qPBT
attribute [local instance] _root_.MIPStarRE.QPBT.WinImplications.linePointFintypeCanonical

theorem solution (P : _root_.MIPStarRE.QPBT.AdmissibleParams) (W : _root_.MIPStarRE.QPBT.PauliKind)
    (z : _root_.MIPStarRE.QPBT.PauliSpace P) (f : Fin (P.m * P.d + 1) → _root_.MIPStarRE.QPBT.PauliScalar P)
    (a : _root_.MIPStarRE.QPBT.PauliScalar P)
    (hwin : _root_.MIPStarRE.QPBT.pauliWinPredicate P
      ((.dline W), _root_.MIPStarRE.QPBT.pauliCL P (.dline W) z)
      ((.point W), _root_.MIPStarRE.QPBT.pauliCL P (.point W) z)
      (.dlinePoly f) (.value a) = true) :
    ∀ t : _root_.MIPStarRE.QPBT.ScalarQ P.toLdParams,
      (_root_.MIPStarRE.QPBT.pauliToLd P W z).point =
          (_root_.MIPStarRE.QPBT.dLineDescOf P.toLdParams
            (_root_.MIPStarRE.QPBT.ldDLineCL P.toLdParams (_root_.MIPStarRE.QPBT.pauliToLd P W z))).base +
            t • (_root_.MIPStarRE.QPBT.dLineDescOf P.toLdParams
              (_root_.MIPStarRE.QPBT.ldDLineCL P.toLdParams (_root_.MIPStarRE.QPBT.pauliToLd P W z))).direction →
        _root_.MIPStarRE.QPBT.evalCoefficient f t = a := by
  rw [_root_.MIPStarRE.QPBT.WinImplications.pauliCL_dline_eq, _root_.MIPStarRE.QPBT.WinImplications.pauliCL_point_eq] at hwin
  have hc : _root_.MIPStarRE.QPBT.pauliDlinePointCondition P W
      (_root_.MIPStarRE.QPBT.ProjectiveSetting.contentOfLine P W
        (_root_.MIPStarRE.QPBT.dLineDescOf P.toLdParams (_root_.MIPStarRE.QPBT.ldDLineCL P.toLdParams (_root_.MIPStarRE.QPBT.pauliToLd P W z))))
      (_root_.MIPStarRE.QPBT.ProjectiveSetting.contentOfPoint P W (_root_.MIPStarRE.QPBT.pauliToLd P W z).point) f a := by
    simpa [_root_.MIPStarRE.QPBT.pauliWinPredicate, _root_.MIPStarRE.QPBT.validPauliAnswer] using hwin
  intro t ht
  apply hc t
  rw [_root_.MIPStarRE.QPBT.WinImplications.pauliPointBlock_contentOfPoint, _root_.MIPStarRE.QPBT.WinImplications.pauliPointBlock_contentOfLine,
    _root_.MIPStarRE.QPBT.WinImplications.pauliDirectionBlock_contentOfLine P W
      (_root_.MIPStarRE.QPBT.dLineDescOf P.toLdParams (_root_.MIPStarRE.QPBT.ldDLineCL P.toLdParams (_root_.MIPStarRE.QPBT.pauliToLd P W z)))
      (by rfl)]
  funext j
  exact congrFun ht j
