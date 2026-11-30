-- Prove2me | solution 1 for GlobalTheory.NormSum.Minor.minors_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:19:23.661124+00:00
-- url     : https://prove2.me/submissions/637ea117-52e6-4447-93f7-f913de86372e

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_3c.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CardToMultisetEqDegree
import Definitions.hex_7d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_DifferentiablePolyDeriv
import Definitions.hex_7c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_MulConjTransposeEqOneOfOrthonormal
import Definitions.hex_62.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ApplyAtOriginMinorProductLinear
import Theorems.hex_e4.hex_8c.Thm_GlobalTheory_NormSum_Minor_det_submatrix_mul
import Theorems.hex_62.hex_84.Thm_GlobalTheory_NormSum_Minor_det_submatrix_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.Minor
open ReciprocityTheory.ChartRestriction.G Matrix
namespace GlobalTheory.NormSum.Minor
theorem _root_.solution {a d : ℕ} {u : Matrix (Fin d) (Fin d) ℂ} (hu : u ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (s' s'' : Incr a d) :
    ∑ s : Incr a d, (u.submatrix s'.1 s.1).det * star (u.submatrix s''.1 s.1).det = if s' = s'' then 1 else 0 := by
  rw [← det_submatrix_one, ← (Matrix.mem_unitaryGroup_iff.1 hu), det_submatrix_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← det_conjTranspose, conjTranspose_submatrix, star_eq_conjTranspose]
end GlobalTheory.NormSum.Minor
