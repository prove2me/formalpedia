-- Prove2me | solution 1 for Formalism.NOK.wCut_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T20:23:37.235088+00:00
-- url     : https://prove2.me/submissions/ac265f49-ab20-49ee-b0fa-9794d5a521f7

import Definitions.hex_15.hex_08.Def_Formalism_GaussValuationBounds_Statement
import Definitions.hex_14.hex_78.Def_Formalism_GaussValuationBounds_GaussValueContraction_WStepContract
import Theorems.hex_0f.hex_ad.Thm_Formalism_NOK_wCycle_proof
import Theorems.hex_f7.hex_bf.Thm_Formalism_NOK_wThin_proof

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
theorem _root_.solution : WCut := by
  intro n _ ℓ lam h G a H c j hℓ hlam hh hG hH hthin hstep
  have hd : 0 < ℓ - 1 := by linarith
  set X₀ := (2 * h + lam) / (ℓ - 1) + 2 with hX₀def
  have hX₀ : 0 ≤ X₀ := by
    have : 0 ≤ (2 * h + lam) / (ℓ - 1) := div_nonneg (by linarith) hd.le
    linarith
  have hA : ∀ i, a i ≤ X₀ := wCycle_proof n ℓ lam (2 * h) a H hℓ hlam hH hstep
  have := wThin_proof ℓ lam G X₀ j (fun k => a (c + ((j - k : ℕ) : ZMod n)))
    (fun k => H (c + ((j - k : ℕ) : ZMod n))) hℓ hlam hG hX₀ (hA _)
    (fun k hk => hthin (j - k) (by omega) (by omega))
    (by
      intro k hk
      have e1 : ((j - k : ℕ) : ZMod n) = ((j - (k + 1) : ℕ) : ZMod n) + 1 := by
        rw [show j - k = (j - (k + 1)) + 1 by omega]
        push_cast
        ring
      have e2 : c + ((j - k : ℕ) : ZMod n) - 1 = c + ((j - (k + 1) : ℕ) : ZMod n) := by
        rw [e1]; ring
      have h1 := hstep (c + ((j - k : ℕ) : ZMod n))
      rw [e2] at h1
      exact h1)
  simpa using this
end Formalism.NOK
