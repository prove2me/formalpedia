-- Prove2me | solution 1 for DelegatedMenuCore.capped_menu_monotone
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T08:00:51.174356+00:00
-- url     : https://prove2.me/submissions/cd599006-4ff5-4759-bc9b-acd9eca99738

import Definitions.hex_21.hex_23.Def_DelegatedMenuCore_8D6VHG

open DelegatedMenuCore

theorem solution (v1 v2 C : Int) (h12 : v1 ≤ v2) :
    imin v1 C ≤ imin v2 C ∧ imin v1 C ≤ C ∧ imin v1 C ≤ v1 := by
  unfold imin
  split <;> split <;> omega
