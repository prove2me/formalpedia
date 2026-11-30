-- Prove2me | solution 1 for GlobalTheory.ThetaConj.U_U
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:09:29.135865+00:00
-- url     : https://prove2.me/submissions/a12d982c-8695-402b-a4a7-d9e0e8e5f5d7

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_18.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_PderivIterEqPderivListOfDifferentiableOn
import Definitions.hex_b2.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsTraceCompatibleTorusEmbeddingStandardTorus
import Theorems.hex_bf.hex_b3.Thm_GlobalTheory_ThetaConj_Hf_add_left
import Theorems.hex_7e.hex_fe.Thm_GlobalTheory_ThetaConj_Hf_add_right
import Theorems.hex_2c.hex_3d.Thm_GlobalTheory_ThetaConj_Hf_conj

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
noncomputable section
open GlobalTheory GlobalTheory.ThetaConj
namespace GlobalTheory.ThetaConj
theorem _root_.solution (D : D7) (T : Tor D) {N N' : ℕ} (x y : VC D N N') (F : VC D N N' → ℂ) (z : VC D N N') :
    U D T x (U D T y F) z = ee (-(Hf D T x y).im / 2) * U D T (x + y) F z := by
  unfold U ee
  rw [add_assoc z x y, mul_assoc, ← Complex.exp_add, mul_left_comm, ← Complex.exp_add]
  congr 2
  rw [Hf_add_left, Hf_add_right, Hf_add_left, Hf_add_right, Hf_add_right, Hf_conj D T x y]
  have := Complex.sub_conj (Hf D T x y)
  push_cast at this ⊢
  linear_combination (-(Real.pi : ℂ) / 2) * this
end GlobalTheory.ThetaConj
