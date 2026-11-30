-- Prove2me | solution 1 for GlobalTheory.T.vandermonde_squares
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:07:56.630304+00:00
-- url     : https://prove2.me/submissions/b4b7c545-7d27-4262-bf57-76c9174feddc

import Mathlib
import Definitions.hex_f4.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VandermondeSquares
import Mathlib
import Definitions.hex_54.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TZero
import Definitions.hex_2e.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VandermondeSquaresStatement
import Theorems.hex_c4.hex_f4.Thm_GlobalTheory_CompanionTheory_CoefId_det_vandermonde_sq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset GlobalTheory.CompanionTheory.CoefId
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {n : ℕ} (z : Fin n → ℂ), (Matrix.of fun i j : Fin n => (z i ^ 2) ^ (n - 1 - (j : ℕ))).det = (Matrix.of fun i j : Fin n => z i ^ (n - 1 - (j : ℕ))).det * ∏ p ∈ prs n, (z p.1 + z p.2) := by
  first | exact @GlobalTheory.CompanionTheory.CoefId.det_vandermonde_sq | exact GlobalTheory.CompanionTheory.CoefId.det_vandermonde_sq | (intros; apply GlobalTheory.CompanionTheory.CoefId.det_vandermonde_sq <;> assumption)
end _root_.GlobalTheory.T
