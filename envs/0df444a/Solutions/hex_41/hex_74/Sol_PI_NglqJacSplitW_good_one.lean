-- Prove2me | solution 1 for PI.NglqJacSplitW.good_one
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T08:40:03.330517+00:00
-- url     : https://prove2.me/submissions/68b9bb85-cf8a-44b5-b177-49ba075b3eae

import Mathlib
import Definitions.hex_82.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_JacobianTransvectionSplitting_FactorOneOfDiscrete
import Definitions.hex_f6.hex_1b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_JacobianTransvectionSplitting_GoodTransvection
import Theorems.hex_83.hex_e1.Thm_PI_NglqJacSplitW_chiM_one
import Theorems.hex_93.hex_5d.Thm_PI_NglqJacSplitW_modF_of_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal
open PI PI.NglqJacSplitW
variable {F : Type} [Field F] [TopologicalSpace F] [IsTopologicalDivisionRing F] [T2Space F]
  [LocallyCompactSpace F] [SecondCountableTopology F]
  {ι : Type} [Fintype ι] [DecidableEq ι]
namespace PI.NglqJacSplitW
theorem _root_.solution : Good (1 : Matrix ι ι F) := by
  intro h
  rw [chiM_one, det_one, modF_of_ne (one_ne_zero : (1 : F) ≠ 0)]
  simp
end PI.NglqJacSplitW
