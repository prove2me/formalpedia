-- Prove2me | solution 1 for MIPStarRE.QPBT.Palomar.lowDegreeQuestionPMF_map
-- status  : ACCEPTED   (prove)
-- author  : @Dengnifer
-- created : 2026-10-28T00:51:20.822034+00:00
-- url     : https://prove2.me/submissions/50e188a3-88e3-49eb-aecf-85b859ea1529

-- Generated proof for MIPStarRE.QPBT.Palomar.lowDegreeQuestionPMF_map.
import Definitions.hex_34.hex_ec.Def_LIDT_MIPStarRE_LDT_Basic_AxisParallelLine
import Definitions.hex_2e.hex_d7.Def_LIDT_MIPStarRE_LDT_Basic_DiagonalLine
import Definitions.hex_b8.hex_85.Def_LIDT_MIPStarRE_LDT_Basic_Distribution
import Definitions.hex_b0.hex_4d.Def_LIDT_MIPStarRE_LDT_Basic_LinePolynomials
import Definitions.hex_3e.hex_8c.Def_LIDT_MIPStarRE_LDT_Basic_LowDegreePolynomial
import Definitions.hex_17.hex_1a.Def_LIDT_MIPStarRE_LDT_Basic_OpFamily
import Definitions.hex_0a.hex_11.Def_LIDT_MIPStarRE_LDT_Basic_PMFAverages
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
import Definitions.hex_60.hex_a0.Def_QPBT_QPBT_Algebra_FieldBasis
import Definitions.hex_7c.hex_cf.Def_QPBT_QPBT_Games_Defs
import Definitions.hex_c7.hex_61.Def_QPBT_QPBT_Palomar_Definitions
import Definitions.hex_f7.hex_7f.Def_QPBT_QPBT_Palomar_LowDegreeGameBridge
import Definitions.hex_55.hex_df.Def_QPBT_QPBT_Test_LowDegreeGame
import Mathlib
import Theorems.hex_c3.hex_50.Thm_LIDT_MIPStarRE_LDT_Distribution_IsProbability_map
import Theorems.hex_db.hex_67.Thm_LIDT_MIPStarRE_LDT_Distribution_toPMF_map

namespace LIDT.MIPStarRE.LDT
end LIDT.MIPStarRE.LDT
namespace MIPStarRE.QPBT.Palomar
end MIPStarRE.QPBT.Palomar

/-!
# Exact bridge for the compact low individual degree game

This module identifies the compact product-space game with the existing
low-degree game.  The bridge is by explicit equivalences of question
coordinates and answer summands.  It preserves the question PMF, every branch
of the Boolean verifier, and the value of every compact strategy exactly.

## References

`references/qpbt-paper/08_classical_and_quantum_low_degree_tests.tex:31-440`.
-/



open scoped BigOperators

open MIPStarRE.QPBT.Palomar

open LIDT.MIPStarRE.LDT

theorem solution (P : _root_.MIPStarRE.QPBT.LdParams) :
    (_root_.MIPStarRE.QPBT.Palomar.lowDegreeQuestionPMF (_root_.MIPStarRE.QPBT.Palomar.LowDegreeParams.ofLdParams P)
        (_root_.MIPStarRE.QPBT.binaryRepresentation P.model)).map
        (_root_.MIPStarRE.QPBT.Palomar.lowDegreeQuestionPairEquiv P) =
      (_root_.MIPStarRE.QPBT.ldGame P).μ.toPMF (_root_.MIPStarRE.QPBT.ldGame P).μ_prob := by
  let compactMap := fun z :
      (_root_.MIPStarRE.QPBT.Palomar.LowDegreeType × _root_.MIPStarRE.QPBT.Palomar.LowDegreeType) ×
        _root_.MIPStarRE.QPBT.Palomar.LowDegreeSpace (_root_.MIPStarRE.QPBT.Palomar.LowDegreeParams.ofLdParams P) (_root_.MIPStarRE.QPBT.ScalarQ P) =>
    ((z.1.1, _root_.MIPStarRE.QPBT.Palomar.lowDegreeMap (_root_.MIPStarRE.QPBT.Palomar.LowDegreeParams.ofLdParams P)
        (_root_.MIPStarRE.QPBT.binaryRepresentation P.model) z.1.1 z.2),
      (z.1.2, _root_.MIPStarRE.QPBT.Palomar.lowDegreeMap (_root_.MIPStarRE.QPBT.Palomar.LowDegreeParams.ofLdParams P)
        (_root_.MIPStarRE.QPBT.binaryRepresentation P.model) z.1.2 z.2))
  let originalMap := fun z :
      (_root_.MIPStarRE.QPBT.LdType × _root_.MIPStarRE.QPBT.LdType) ×
        _root_.MIPStarRE.QPBT.LdSpace P =>
    ((z.1.1, _root_.MIPStarRE.QPBT.ldCL P z.1.1 z.2),
      (z.1.2, _root_.MIPStarRE.QPBT.ldCL P z.1.2 z.2))
  have hcomm : _root_.MIPStarRE.QPBT.Palomar.lowDegreeQuestionPairEquiv P ∘ compactMap =
      originalMap ∘ _root_.MIPStarRE.QPBT.Palomar.lowDegreeSourceEquiv P := by
    funext z
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · exact _root_.MIPStarRE.QPBT.Palomar.lowDegreeMap_equiv P z.1.1 z.2
    · apply Prod.ext
      · rfl
      · exact _root_.MIPStarRE.QPBT.Palomar.lowDegreeMap_equiv P z.1.2 z.2
  rw [show _root_.MIPStarRE.QPBT.Palomar.lowDegreeQuestionPMF (_root_.MIPStarRE.QPBT.Palomar.LowDegreeParams.ofLdParams P)
      (_root_.MIPStarRE.QPBT.binaryRepresentation P.model) =
        (PMF.uniformOfFintype _).map compactMap by rfl]
  rw [PMF.map_comp, hcomm, ← PMF.map_comp]
  rw [_root_.LIDT.PMF.uniformOfFintype_map_equiv (_root_.MIPStarRE.QPBT.Palomar.lowDegreeSourceEquiv P)]
  have hmap :=
    (_root_.LIDT.MIPStarRE.LDT.Distribution.toPMF_map
      (_root_.LIDT.MIPStarRE.LDT.uniformDistribution
        ((_root_.MIPStarRE.QPBT.LdType × _root_.MIPStarRE.QPBT.LdType) ×
          _root_.MIPStarRE.QPBT.LdSpace P))
      (_root_.LIDT.MIPStarRE.LDT.uniformDistribution_isProbability
        ((_root_.MIPStarRE.QPBT.LdType × _root_.MIPStarRE.QPBT.LdType) ×
          _root_.MIPStarRE.QPBT.LdSpace P)) originalMap).symm
  rw [_root_.LIDT.MIPStarRE.LDT.uniformDistribution_toPMF] at hmap
  simpa only [_root_.MIPStarRE.QPBT.ldGame, _root_.MIPStarRE.QPBT.ldQuestionDistribution] using hmap
