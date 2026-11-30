-- Prove2me | solution 1 for GlobalTheory.MonicFactorDegree.subst_coeff_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:03:32.931078+00:00
-- url     : https://prove2.me/submissions/7e5cef89-2025-4239-af8a-83cc93c5afd7

import Mathlib
import Definitions.hex_fc.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MonicFactorCoeffNatDegreeLe
import Theorems.hex_1e.hex_f9.Thm_GlobalTheory_MonicFactorDegree_term_coeff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.MonicFactorDegree
variable {κ : Type} [Field κ]
namespace GlobalTheory.MonicFactorDegree
theorem _root_.solution (D : ℕ) (P : Polynomial (Polynomial κ)) (i k : ℕ) :
    ((subst D P).coeff (k + D * i)).coeff i = (P.coeff i).coeff k := by
  simp only [subst, coe_eval₂RingHom, eval₂_eq_sum, Polynomial.sum, finset_sum_coeff, term_coeff]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Ne.symm hj]
  · intro hi; simp [notMem_support_iff.mp hi]
end GlobalTheory.MonicFactorDegree
