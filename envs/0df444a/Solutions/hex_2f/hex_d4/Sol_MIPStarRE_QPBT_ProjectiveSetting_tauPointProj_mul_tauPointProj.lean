-- Prove2me | solution 1 for MIPStarRE.QPBT.ProjectiveSetting.tauPointProj_mul_tauPointProj
-- status  : ACCEPTED   (prove)
-- author  : @Dengnifer
-- created : 2026-10-27T23:52:45.107858+00:00
-- url     : https://prove2.me/submissions/608bdf23-17da-4ab7-b038-352e1bbb0f5b

-- Generated proof for MIPStarRE.QPBT.ProjectiveSetting.tauPointProj_mul_tauPointProj.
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
import Definitions.hex_f9.hex_2d.Def_LIDT_MIPStarRE_Quantum_FiniteMatrix_Basic
import Definitions.hex_60.hex_a0.Def_QPBT_QPBT_Algebra_FieldBasis
import Definitions.hex_c3.hex_a7.Def_QPBT_QPBT_Algebra_LowDegreeCode
import Definitions.hex_90.hex_d1.Def_QPBT_QPBT_Algebra_Pauli
import Definitions.hex_73.hex_75.Def_QPBT_QPBT_Observables_ExpandedDefs
import Definitions.hex_16.hex_4a.Def_QPBT_QPBT_Test_PauliBasisTest
import Mathlib

namespace LIDT.MIPStarRE.LDT
end LIDT.MIPStarRE.LDT
namespace LIDT.MIPStarRE.LDT.Preliminaries
end LIDT.MIPStarRE.LDT.Preliminaries
namespace LIDT.MIPStarRE.Quantum
end LIDT.MIPStarRE.Quantum
namespace MIPStarRE.QPBT
end MIPStarRE.QPBT
namespace MIPStarRE.QPBT.ProjectiveSetting
end MIPStarRE.QPBT.ProjectiveSetting

/-!
# Expanded registers and point measurements

This module adjoins two EPR pairs to a heterogeneous Pauli-basis-test strategy,
records the four register placements used in the analysis, and defines the
expanded point observables and measurements. Fourier inversion identifies their
effects with a convolution of projectors and proves completeness and projectivity.

## References

The constructions formalize blueprint `def:expanded-state`,
`def:expanded-observables`, `def:expanded-point-measurement`, and
`def:expanded-point-trace-projection`. Their paper source is
`references/qpbt-paper/14_analysis_of_the_pauli_basis_test.tex:367-418`.
-/



open scoped BigOperators Matrix MatrixOrder ComplexOrder

open MIPStarRE.QPBT

open LIDT.MIPStarRE.LDT hiding Measurement
open LIDT.MIPStarRE.Quantum
open LIDT.MIPStarRE.LDT.Preliminaries















open MIPStarRE.QPBT.ProjectiveSetting

variable {P : _root_.MIPStarRE.QPBT.AdmissibleParams} {ε : ℝ}

theorem solution (W : _root_.MIPStarRE.QPBT.PauliKind)
    (u : Fin P.m → _root_.MIPStarRE.QPBT.PauliScalar P) (a b : _root_.MIPStarRE.QPBT.PauliScalar P) :
    _root_.MIPStarRE.QPBT.ProjectiveSetting.tauPointProj W u a * _root_.MIPStarRE.QPBT.ProjectiveSetting.tauPointProj W u b =
      if a = b then _root_.MIPStarRE.QPBT.ProjectiveSetting.tauPointProj W u a else 0 := by
  classical
  unfold _root_.MIPStarRE.QPBT.ProjectiveSetting.tauPointProj
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  by_cases hab : a = b
  · subst b
    rw [if_pos rfl]
    apply Finset.sum_congr rfl
    intro e he
    rw [Finset.sum_eq_single e]
    · rw [_root_.MIPStarRE.QPBT.pauliProj_mul_pauliProj, if_pos rfl]
    · intro f hf hfe
      rw [_root_.MIPStarRE.QPBT.pauliProj_mul_pauliProj, if_neg hfe.symm]
    · exact fun h => (h he).elim
  · rw [if_neg hab]
    apply Finset.sum_eq_zero
    intro e he
    apply Finset.sum_eq_zero
    intro f hf
    rw [_root_.MIPStarRE.QPBT.pauliProj_mul_pauliProj, if_neg]
    intro hef
    apply hab
    rw [← (Finset.mem_filter.mp he).2, ← (Finset.mem_filter.mp hf).2, hef]
