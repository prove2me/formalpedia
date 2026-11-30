-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CoefId.det_rev_vandermonde
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:57:01.71675+00:00
-- url     : https://prove2.me/submissions/24bb2b27-7c12-411a-9dc2-ee1a581afc52

import Mathlib
import Definitions.hex_54.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TZero
import Definitions.hex_f4.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VandermondeSquares
import Theorems.hex_a6.hex_00.Thm_GlobalTheory_CompanionTheory_CoefId_prod_prs_eq_iter

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CoefId
namespace GlobalTheory.CompanionTheory.CoefId
theorem _root_.solution {n : ℕ} (v : Fin n → ℂ) :
    (Matrix.of fun i j : Fin n => v i ^ (n - 1 - (j : ℕ))).det =
      ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) : ℤ) : ℂ) *
        ∏ p ∈ prs n, (v p.2 - v p.1) := by
  have h : (Matrix.of fun i j : Fin n => v i ^ (n - 1 - (j : ℕ))) =
      (Matrix.vandermonde v).submatrix id (Fin.revPerm : Equiv.Perm (Fin n)) := by
    ext i j
    have : n - 1 - (j : ℕ) = n - (j + 1) := by omega
    simp [Matrix.vandermonde_apply, Fin.val_rev, this]
  rw [h, Matrix.det_permute', Matrix.det_vandermonde, prod_prs_eq_iter]
end GlobalTheory.CompanionTheory.CoefId
