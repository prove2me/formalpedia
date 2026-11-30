-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CoefId.Unique.lev_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:08:51.002373+00:00
-- url     : https://prove2.me/submissions/2a2b510b-35fa-4dc3-8d81-b7d2509bedaf

import Mathlib
import Definitions.hex_54.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TZero
import Definitions.hex_0b.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScoreRigidityPermEqOne
import Theorems.hex_30.hex_b5.Thm_GlobalTheory_CompanionTheory_CoefId_Unique_lev_symm_le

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
theorem _root_.solution {lev : Fin n → ℕ} (hlev : Monotone lev) {L : Fin n → ℤ} (hL : StrictAnti L)
    (σ : Equiv.Perm (Fin n)) (T : Finset (Fin n × Fin n)) (hT : T ⊆ prs n)
    (hs : ∀ a, score T a = score (tZero lev) a + 2 * (L a - L (σ a))) (a : Fin n) :
    lev (σ a) = lev a := by
  have hle : ∀ a, lev (σ.symm a) ≤ lev a := lev_symm_le hlev hL σ T hT hs
  have hsum : ∑ a, lev (σ.symm a) = ∑ a, lev a := Equiv.sum_comp σ.symm lev
  have h := (Finset.sum_eq_sum_iff_of_le (fun a _ => hle a)).1 hsum (σ a) (Finset.mem_univ _)
  simpa using h.symm
end GlobalTheory.CompanionTheory.CoefId.Unique
