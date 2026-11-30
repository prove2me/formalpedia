-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_det_vandermonde_shift_c3f407ccdf4c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T03:54:18.97385+00:00
-- url     : https://prove2.me/submissions/cbad79f0-9052-49a0-8e54-91ae3faa40ee

import Mathlib
import Definitions.hex_50.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntMuOneDet

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntMuOne
open Matrix Finset
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntMuOne
theorem _root_.solution (j m : ℕ) :
    (vandermonde fun r : Fin m => ((j + r : ℕ) : ℚ)).det = ∏ i : Fin m, ((i : ℕ).factorial : ℚ) := by
  have h : (fun r : Fin m => ((j + r : ℕ) : ℚ)) = fun r : Fin m => ((r : ℕ) : ℚ) + j := by
    ext r; push_cast; ring
  rw [h, det_vandermonde_add]
  cases m with
  | zero => simp
  | succ n =>
    rw [det_vandermonde_id_eq_superFactorial, ← Nat.prod_range_factorial_succ,
      Fin.prod_univ_eq_prod_range (fun i => ((i.factorial : ℕ) : ℚ)) (n + 1), prod_range_succ']
    push_cast
    simp
end GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntMuOne
