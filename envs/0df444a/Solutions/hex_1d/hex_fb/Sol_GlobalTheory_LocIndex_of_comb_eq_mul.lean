-- Prove2me | solution 1 for GlobalTheory.LocIndex.of_comb_eq_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:05:31.334067+00:00
-- url     : https://prove2.me/submissions/3cfb3713-ea7c-4a1e-bf54-d639c0f35846

import Mathlib
import Definitions.hex_67.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPart
import Definitions.hex_58.hex_8a.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_DegStB
import Definitions.hex_f6.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticePadicGradingCompare

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.LieHt GlobalTheory.LieRead Module
open GlobalTheory GlobalTheory.LocIndex
namespace GlobalTheory.LocIndex
theorem _root_.solution {K : Type} [Field K] [NumberField K] {n : ℕ} (v w : Fin n → Fin n → K)
    (A : Matrix (Fin n) (Fin n) (𝓞 K)) (hw : ∀ k, w k = ∑ l, A l k • v l) :
    (Matrix.of fun i k => w k i) = (Matrix.of fun i k => v k i) * A.map (algebraMap (𝓞 K) K) := by
  ext i k
  rw [Matrix.of_apply, hw k, Matrix.mul_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Pi.smul_apply, Matrix.of_apply, Matrix.map_apply, ← algebraMap_smul K (A l k) (v l i), smul_eq_mul, mul_comm]
end GlobalTheory.LocIndex
