-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CoefId.Unique.tZero_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:00:10.631368+00:00
-- url     : https://prove2.me/submissions/1d24a5d3-50ef-4d35-917c-6a820a6010da

import Mathlib
import Definitions.hex_54.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TZero
import Definitions.hex_0b.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScoreRigidityPermEqOne
import Theorems.hex_5c.hex_2e.Thm_GlobalTheory_CompanionTheory_CoefId_Unique_pair_sum
import Theorems.hex_d6.hex_5c.Thm_GlobalTheory_CompanionTheory_CoefId_Unique_tZero_subset
import Theorems.hex_fc.hex_1b.Thm_GlobalTheory_CompanionTheory_CoefId_Unique_tZero_term

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset GlobalTheory.CompanionTheory.CoefId
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CoefId GlobalTheory.CompanionTheory.CoefId.Unique
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.CoefId.Unique
theorem _root_.solution (lev : Fin n → ℕ) (hlev : Monotone lev) (v : Fin n → ℤ)
    (h1 : ∀ a b, lev a < lev b → v b ≤ v a) (h2 : ∀ a b, a < b → lev a = lev b → v a ≤ v b) :
    ∑ a, v a * score (tZero lev) a = ∑ p ∈ prs n, max (v p.1) (v p.2) := by
  rw [pair_sum v _ (tZero_subset lev)]
  exact Finset.sum_congr rfl (tZero_term lev hlev v h1 h2)
end GlobalTheory.CompanionTheory.CoefId.Unique
