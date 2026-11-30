-- Prove2me | solution 1 for MIPStarRE.QPBT.combinedPairSubmeasurement_missing
-- status  : ACCEPTED   (prove)
-- author  : @Dengnifer
-- created : 2026-10-27T21:55:47.152355+00:00
-- url     : https://prove2.me/submissions/75f61012-145e-4d2f-a82e-7250f7524130

-- Generated proof for MIPStarRE.QPBT.combinedPairSubmeasurement_missing.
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
import Definitions.hex_f5.hex_c1.Def_LIDT_MIPStarRE_LDT_Preliminaries_Polynomials
import Definitions.hex_42.hex_fd.Def_LIDT_MIPStarRE_LDT_Tactic_AvgCongr
import Definitions.hex_8a.hex_1f.Def_LIDT_MIPStarRE_LDT_Test_StrategyCore
import Definitions.hex_f9.hex_2d.Def_LIDT_MIPStarRE_Quantum_FiniteMatrix_Basic
import Definitions.hex_c1.hex_e3.Def_LIDT_MIPStarRE_Quantum_Measurement
import Definitions.hex_60.hex_a0.Def_QPBT_QPBT_Algebra_FieldBasis
import Definitions.hex_47.hex_17.Def_QPBT_QPBT_Combining_Defs
import Definitions.hex_29.hex_19.Def_QPBT_QPBT_Combining_PairCompletion
import Definitions.hex_a7.hex_e7.Def_QPBT_QPBT_Test_LowDegreeGameMeasurements
import Definitions.hex_16.hex_4a.Def_QPBT_QPBT_Test_PauliBasisTest
import Mathlib

namespace LIDT.MIPStarRE.Quantum
end LIDT.MIPStarRE.Quantum
namespace MIPStarRE.QPBT
end MIPStarRE.QPBT
namespace MIPStarRE.QPBT.DistanceCalculus
end MIPStarRE.QPBT.DistanceCalculus

/-!
# Restricting and completing global polynomial-pair measurements

The combining map embeds pairs of bounded individual-degree polynomials into
extended polynomials. Restricting a measurement along this embedding produces a
submeasurement whose missing operator is the sum of the noncombined effects.
Relabeling those effects by one specified pair completes the measurement and
preserves projectivity.

These algebraic constructions do not establish the concentration estimate
`eq:qld-g-non-separable` or the point consistency required by
`exists_globalPairWitness`; those are separate quantitative obligations.

## References

- Blueprint `lem:qld-4-7`.
- `references/qpbt-paper/14_analysis_of_the_pauli_basis_test.tex:1375-1404`,
  `eq:qld-sgg-completeness` and the final completion paragraph.
-/



open MIPStarRE.QPBT

open scoped BigOperators MatrixOrder

theorem solution (P : _root_.MIPStarRE.QPBT.AdmissibleParams)
    {carrier : Type*} [Fintype carrier] [DecidableEq carrier]
    (measurement : _root_.LIDT.MIPStarRE.Quantum.Measurement
      (_root_.LIDT.MIPStarRE.LDT.Preliminaries.polyFunc (2 * P.m + 2) (_root_.MIPStarRE.QPBT.PauliScalar P) P.d) carrier) :
    1 - (_root_.MIPStarRE.QPBT.combinedPairSubmeasurement P measurement).total =
      ∑ polynomial ∈ Finset.univ.filter
        (fun polynomial => polynomial ∉ Set.range (_root_.MIPStarRE.QPBT.combinedPolyEmbedding P)),
        measurement.effect polynomial := by
  classical
  have htotal : (_root_.MIPStarRE.QPBT.combinedPairSubmeasurement P measurement).total =
      ∑ polynomial ∈ Finset.univ.filter
        (fun polynomial => polynomial ∈ Set.range (_root_.MIPStarRE.QPBT.combinedPolyEmbedding P)),
        measurement.effect polynomial := by
    change (∑ pair, measurement.effect (_root_.MIPStarRE.QPBT.combinedPolyEmbedding P pair)) = _
    rw [← Finset.sum_image (fun first _ second _ heq =>
      (_root_.MIPStarRE.QPBT.combinedPolyEmbedding P).injective heq)]
    congr 1
    ext polynomial
    simp
  rw [htotal, ← measurement.sum_eq_one]
  apply sub_eq_iff_eq_add.mpr
  exact (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun polynomial => polynomial ∈ Set.range (_root_.MIPStarRE.QPBT.combinedPolyEmbedding P))
    measurement.effect).symm.trans (add_comm _ _)
