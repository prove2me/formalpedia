-- Prove2me | solution 1 for Airr_9GB8VE.ElementaryNumberTheoryCore.minPrimeFactor_spec
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:58:50.946396+00:00
-- url     : https://prove2.me/submissions/6853910e-b1f3-4e95-8297-ec75265e0f5a

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE
import Theorems.hex_1b.hex_9b.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_minPrimeFactorLoop_spec

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem solution (n : Nat) (hn : 2 ≤ n) :
    IsPrime (minPrimeFactor n) ∧ minPrimeFactor n ∣ n ∧
    ∀ k, 2 ≤ k → k < minPrimeFactor n → ¬(k ∣ n) := by
  unfold minPrimeFactor
  have hnot : ¬(n < 2) := by omega
  simp only [hnot, ↓reduceIte]
  exact minPrimeFactorLoop_spec n 2 n (Nat.le_refl 2) hn (by omega) (fun _ hk2 hlt => by omega)
