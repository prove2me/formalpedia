-- Prove2me | solution 1 for GlobalTheory.WeightOrderLemmas.fock_qf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:46:39.349134+00:00
-- url     : https://prove2.me/submissions/045edce6-80c7-48f9-9672-b665dc94396b

import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_05.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_WeightVariableFormula
import Theorems.hex_b2.hex_0b.Thm_GlobalTheory_WeightOrderLemmas_fock_X_mul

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
open GlobalTheory GlobalTheory.WeightOrderLemmas
open MvPolynomial
open scoped MonomialOrder
variable {σ ι κ : Type} [Fintype σ] [Fintype ι] [Fintype κ] (x y : ι → κ → σ)
variable {K : Type} [Field K]
namespace GlobalTheory.WeightOrderLemmas
theorem _root_.solution (i : ι) (f g : MvPolynomial σ K) : fock σ K (f * qf x y K i) g = fock σ K f (lp x y i g) := by
  unfold qf lp
  rw [Finset.mul_sum, map_sum, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← fock_X_mul, ← fock_X_mul]
  congr 2; ring
end GlobalTheory.WeightOrderLemmas
