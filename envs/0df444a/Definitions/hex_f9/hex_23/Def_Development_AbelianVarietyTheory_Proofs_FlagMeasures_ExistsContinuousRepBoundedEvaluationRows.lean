-- Prove2me | Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContinuousRepBoundedEvaluationRows
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContinuousRepBoundedEvaluationRows
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T05:34:58.786751+00:00
-- url     : https://prove2.me/theorems/f923ad87-2721-504b-a64b-ed254890640c
-- title:
--   Exists Continuous Rep Bounded Evaluation Rows
-- statement:
--   Definitions and structural lemmas for Exists Continuous Rep Bounded Evaluation Rows, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsContinuousRepBoundedEvaluationRows.lean

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_91.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsClosedEmbeddingEntriesInf
import Definitions.hex_49.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RightRegularRepUnitaryStronglyContinuous
import Definitions.hex_4a.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AbsOpIntIntegrable
import Definitions.hex_eb.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ConvolutionSmoothL2Statement
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund
import Theorems.hex_05.hex_3d.Thm_GlobalTheory_RightRegFund_rightReg_unitary_continuous

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalPlaceBasis
open scoped InnerProductSpace ContDiff
namespace GlobalTheory.EvalBound
noncomputable def realRep (B : RowsAut) : B.I.Ginf →* (B.I.L2 B.μf B.fund →L[ℂ] B.I.L2 B.μf B.fund) where
  toFun x := B.R (x, 1)
  map_one' := (GlobalTheory.RightRegFund.rightReg_unitary_continuous B).1
  map_mul' x y := by
    rw [← (GlobalTheory.RightRegFund.rightReg_unitary_continuous B).2.1, Prod.mk_mul_mk, mul_one]
end GlobalTheory.EvalBound


