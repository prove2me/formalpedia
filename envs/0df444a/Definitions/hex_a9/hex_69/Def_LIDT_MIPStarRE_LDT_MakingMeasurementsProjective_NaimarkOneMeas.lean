-- Prove2me | Definitions.hex_a9.hex_69.Def_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_NaimarkOneMeas
-- name    : LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_NaimarkOneMeas
-- status  : Definition
-- author  : @Dengnifer
-- created : 2026-10-27T11:57:26.77999+00:00
-- url     : https://prove2.me/theorems/a9696ac5-5ff3-44dd-b039-d1486672146a
-- title:
--   LIDT definitions: LDT / MakingMeasurementsProjective / NaimarkOneMeas
-- statement:
--   This bundle turns one-measurement Naimark dilation data into projective submeasurements. It provides both the completed option-indexed dilation and its restriction back to the original outcome type for use in later measurement assembly.
--
--   Principal definitions:
--   - The option-indexed conversion produces the completed projective submeasurement on the enlarged outcome type.
--   - The restricted conversion returns the corresponding projective submeasurement on the original outcomes.
--
--   Formalization credit: Sirui Lu, Ruixuan Deng, Yanqiao Zhu, and Zhengfeng Ji (arXiv:2609.19814). Mathematical source: Zhengfeng Ji, Anand Natarajan, Thomas Vidick, John Wright, and Henry Yuen (arXiv:2009.12982).
-- source:
--   https://github.com/LionSR/MIPStarRE/blob/f382c801026f53a9efc260fdee707cb35e0adb15/MIPStarRE/LDT/MakingMeasurementsProjective/NaimarkOneMeas.lean#L477-L510

-- Generated from MIPStarRE/LDT/MakingMeasurementsProjective/NaimarkOneMeas.lean by skeleton subtraction.
import Definitions.hex_34.hex_ec.Def_LIDT_MIPStarRE_LDT_Basic_AxisParallelLine
import Definitions.hex_2e.hex_d7.Def_LIDT_MIPStarRE_LDT_Basic_DiagonalLine
import Definitions.hex_b8.hex_85.Def_LIDT_MIPStarRE_LDT_Basic_Distribution
import Definitions.hex_20.hex_c0.Def_LIDT_MIPStarRE_LDT_Basic_DistributionAvg
import Definitions.hex_6a.hex_59.Def_LIDT_MIPStarRE_LDT_Basic_DistributionUniformSums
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
import Definitions.hex_ff.hex_c2.Def_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_Defs
import Definitions.hex_bb.hex_87.Def_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_NaimarkCore
import Definitions.hex_1d.hex_ec.Def_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_Orthonormalization_RestrictSome
import Definitions.hex_70.hex_3f.Def_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_Projectivization
import Definitions.hex_1f.hex_95.Def_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_Statements
import Definitions.hex_a8.hex_86.Def_LIDT_MIPStarRE_LDT_Preliminaries_BipartiteSelfConsistency_Completion
import Definitions.hex_63.hex_90.Def_LIDT_MIPStarRE_LDT_Preliminaries_BipartiteSelfConsistency_Core
import Definitions.hex_c1.hex_04.Def_LIDT_MIPStarRE_LDT_Preliminaries_CauchySchwarz
import Definitions.hex_42.hex_ac.Def_LIDT_MIPStarRE_LDT_Preliminaries_ComparisonCore
import Definitions.hex_17.hex_74.Def_LIDT_MIPStarRE_LDT_Preliminaries_Defs
import Definitions.hex_bd.hex_d1.Def_LIDT_MIPStarRE_LDT_Preliminaries_DistanceBounds
import Definitions.hex_fc.hex_e5.Def_LIDT_MIPStarRE_LDT_Preliminaries_SwitchSandwichMain_Completeness
import Definitions.hex_b3.hex_e5.Def_LIDT_MIPStarRE_LDT_Preliminaries_SwitchSandwichPrep_ApproxDelta
import Definitions.hex_ad.hex_e7.Def_LIDT_MIPStarRE_LDT_Preliminaries_SwitchSandwichPrep_Core
import Definitions.hex_21.hex_d5.Def_LIDT_MIPStarRE_LDT_Preliminaries_SwitchSandwichPrep_InnerProduct
import Definitions.hex_37.hex_a2.Def_LIDT_MIPStarRE_LDT_Tactic_QuantumNonneg
import Definitions.hex_cc.hex_12.Def_LIDT_MIPStarRE_LDT_Test_Defs
import Definitions.hex_8a.hex_1f.Def_LIDT_MIPStarRE_LDT_Test_StrategyCore
import Definitions.hex_f2.hex_9f.Def_LIDT_MIPStarRE_Quantum_FiniteHilbert
import Definitions.hex_f9.hex_2d.Def_LIDT_MIPStarRE_Quantum_FiniteMatrix_Basic
import Definitions.hex_a0.hex_ba.Def_LIDT_MIPStarRE_Quantum_FiniteMatrix_BlockDiagonal
import Definitions.hex_11.hex_64.Def_LIDT_MIPStarRE_Quantum_FiniteMatrix_NormalizedTrace
import Definitions.hex_0f.hex_41.Def_LIDT_MIPStarRE_Quantum_FiniteMatrix_Order
import Definitions.hex_39.hex_05.Def_LIDT_MIPStarRE_Quantum_FiniteMatrix_TracePairing
import Definitions.hex_c1.hex_e3.Def_LIDT_MIPStarRE_Quantum_Measurement
import Mathlib
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.ProbabilityMassFunction.Monad

namespace LIDT

namespace MIPStarRE.LDT.Preliminaries
end MIPStarRE.LDT.Preliminaries

/-!
# Section 5 — one-measurement Naimark

Unitary-extension machinery and the one-measurement Naimark lemma.
-/

@[expose] public section

open scoped BigOperators MatrixOrder _root_.Matrix ComplexOrder

namespace MIPStarRE.LDT.MakingMeasurementsProjective

open MIPStarRE.LDT
open MIPStarRE.Quantum



-- This is independent of Naimark and could be moved to `LDT/Preliminaries`.






/-! ### Projective submeasurement on the original outcomes -/

/-- The completed one-measurement Naimark dilation as a projective
submeasurement on the `Option α` outcome type.

This is the direct submeasurement interface for the lifted projectors supplied
by `OneMeasNaimarkData`.  The subsequent restriction to the original outcomes
uses `restrictSomeProjSubMeas`. -/
noncomputable def OneMeasNaimarkData.toProjSubMeasOption {α : Type*}
    [Fintype α] [DecidableEq α]
    {d : Type*} [Fintype d] [DecidableEq d]
    (data : OneMeasNaimarkData α d) :
    ProjSubMeas (Option α) (d × Option α) where
  toSubMeas := {
    outcome := data.liftedEffect
    total := ∑ oa, data.liftedEffect oa
    outcome_pos := data.lifted_pos
    sum_eq_total := rfl
    total_le_one := data.lifted_sum_le_one
  }
  proj := fun oa => (data.lifted_isProj oa).isIdempotentElem.eq

/-- Restrict the completed one-measurement Naimark dilation to the original
outcomes.

The one-measurement construction gives a complete projective measurement on
`Option α`; the extra outcome `none` carries the residual mass
`1 - ∑ₐ Mₐ`.  Restricting to the `some a` outcomes gives the projective
submeasurement on the original outcome type used by the tensor-product Naimark
statement. -/
noncomputable def OneMeasNaimarkData.toProjSubMeas {α : Type*}
    [Fintype α] [DecidableEq α]
    {d : Type*} [Fintype d] [DecidableEq d]
    (data : OneMeasNaimarkData α d) :
    ProjSubMeas α (d × Option α) :=
  restrictSomeProjSubMeas data.toProjSubMeasOption


end MIPStarRE.LDT.MakingMeasurementsProjective

end

end LIDT


