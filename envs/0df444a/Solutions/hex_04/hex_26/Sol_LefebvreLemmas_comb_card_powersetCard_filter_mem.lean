-- Prove2me | solution 1 for LefebvreLemmas.comb_card_powersetCard_filter_mem
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:20:54.060804+00:00
-- url     : https://prove2.me/submissions/329a2f84-a458-4057-9fa9-2cb1cf033c4a

import Mathlib

set_option autoImplicit false
theorem solution (n k : ℕ) (x : Fin (n + 1)) :
    ((Finset.univ.powersetCard (k + 1)).filter (fun s : Finset (Fin (n + 1)) => x ∈ s)).card
      = n.choose k := by
  simpa using Finset.card_filter_powersetCard_subset ({x} : Finset (Fin (n + 1))) Finset.univ (k + 1) (Finset.subset_univ _) (by simp)
