-- Prove2me | solution 1 for UpperTheory.V.Cu.IrrKey.tnM_on
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:23:51.491907+00:00
-- url     : https://prove2.me/submissions/7d4ecb8b-834f-4f5f-8f4d-65170db73ed6

import Mathlib
import Definitions.hex_3c.hex_9f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_IrrKey

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open UpperTheory UpperTheory.V UpperTheory.V.Cu UpperTheory.V.Cu.IrrKey
variable {K : Type} [Field K]
namespace UpperTheory.V.Cu.IrrKey
theorem _root_.solution (X B : Matrix (Fin 2) (Fin 2) K) (h : B 1 1 = B 0 0 ∧ B 1 0 = B 0 1) (x : Fin 2 → K) :
    tn X B *ᵥ (Mm *ᵥ x) = (B 0 0 - B 0 1) • (Mm *ᵥ (X *ᵥ x)) := by
  obtain ⟨h1, h2⟩ := h
  ext k
  fin_cases k <;> simp [tn, Mm, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, h1, h2] <;> ring
end UpperTheory.V.Cu.IrrKey
