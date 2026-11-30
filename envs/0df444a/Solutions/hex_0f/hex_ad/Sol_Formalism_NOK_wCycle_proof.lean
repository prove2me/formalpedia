-- Prove2me | solution 1 for Formalism.NOK.wCycle_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T18:39:39.492367+00:00
-- url     : https://prove2.me/submissions/80eb3f53-76a1-4440-91f3-36501ecf28e5

import Definitions.hex_15.hex_08.Def_Formalism_GaussValuationBounds_Statement
import Definitions.hex_14.hex_78.Def_Formalism_GaussValuationBounds_GaussValueContraction_WStepContract
import Theorems.hex_e2.hex_d3.Thm_Formalism_NOK_wStep_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.NOK
namespace Formalism.NOK
theorem _root_.solution : WCycle := by
  intro n _ ℓ lam Hm a H hℓ hlam hH hstep i
  have hd : 0 < ℓ - 1 := by linarith
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ a Finset.univ_nonempty
  have hm : ∀ i, a i ≤ a i₀ := fun i => hi₀ i (Finset.mem_univ i)
  have h1 := hstep (i₀ + 1)
  rw [add_sub_cancel_right] at h1
  have h2 : a i₀ ≤ WStep ℓ Hm lam (a i₀) := le_trans h1 (wStep_mono hℓ (hH _) (hm _))
  have key : a i₀ ≤ (Hm + lam) / (ℓ - 1) + 2 := by
    unfold WStep at h2
    have h3 : a i₀ - 1 ≤ max (Hm / (ℓ - 1)) ((ℓ * a i₀ + (ℓ - 1) * (Hm + lam)) / (ℓ ^ 2 - ℓ + 1)) := by
      linarith
    rcases le_max_iff.mp h3 with h4 | h4
    · have : Hm / (ℓ - 1) ≤ (Hm + lam) / (ℓ - 1) := div_le_div_of_nonneg_right (by linarith) hd.le
      linarith
    · have hD : 0 < ℓ ^ 2 - ℓ + 1 := by nlinarith
      rw [le_div_iff₀ hD] at h4
      have h5 : a i₀ * (ℓ - 1) ≤ Hm + lam + 2 * (ℓ - 1) := by
        by_contra hc
        rw [not_le] at hc
        have := mul_lt_mul_of_pos_left hc hd
        nlinarith
      have : a i₀ ≤ (Hm + lam + 2 * (ℓ - 1)) / (ℓ - 1) := by rw [le_div_iff₀ hd]; exact h5
      have e : (Hm + lam + 2 * (ℓ - 1)) / (ℓ - 1) = (Hm + lam) / (ℓ - 1) + 2 := by
        field_simp
      linarith
  exact le_trans (hm i) key
end Formalism.NOK
