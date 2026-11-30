-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_eval_shTotForm_single_0c9b03d21da0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T18:19:54.163869+00:00
-- url     : https://prove2.me/submissions/bb12b2f2-88c9-4605-b0f8-b3a76252d63d

import Mathlib
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
import Definitions.hex_08.hex_c5.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PShTotIndependent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset
variable (d : IndexData)
namespace GroundTheory.Heights₂.Heights.TheoremB
theorem _root_.solution (a b : Fin d.f → ℚ) (τ : Fin d.f) (i : Fin d.N) :
    eval (fun p => if p = (τ, i) then (1 : ℚ) else 0) (shTotForm d a b) =
      (if i.val < d.j then a τ else 0) + b τ := by
  simp only [shTotForm, map_sum, map_add, map_mul, eval_C, eval_X]
  rw [Finset.sum_eq_single τ]
  · simp [Finset.mem_filter]
  · intro τ' _ hne
    simp [hne]
  · simp
end GroundTheory.Heights₂.Heights.TheoremB
