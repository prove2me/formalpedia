-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_clearsDen_prod_den_a14251d2c53b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T20:42:22.0818+00:00
-- url     : https://prove2.me/submissions/495b4da8-4624-4f07-8c59-099f068e5765

import Mathlib
import Definitions.hex_d1.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_DenseIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial
noncomputable section
namespace GroundTheory.Heights₂.Heights
theorem _root_.solution {s : ℕ} (q : MvPolynomial (Fin s) ℚ) :
    ClearsDen (∏ μ ∈ q.support, (q.coeff μ).den) q := by
  intro μ
  by_cases hμ : μ ∈ q.support
  · rw [← Finset.mul_prod_erase _ _ hμ]
    refine ⟨(q.coeff μ).num * ∏ ν ∈ q.support.erase μ, ((q.coeff ν).den : ℤ), ?_⟩
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  · rw [MvPolynomial.notMem_support_iff.mp hμ, mul_zero]
    exact ⟨0, by simp⟩
end GroundTheory.Heights₂.Heights
