-- Prove2me | solution 1 for Ning2026AFK.thm_4
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-12T01:01:07.453805+00:00
-- url     : https://prove2.me/submissions/c7bfd685-9193-44e1-9f11-d983c5f34c92
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_7b.hex_97.Def_Ning2026AFK_Defs
import Mathlib
import Theorems.hex_46.hex_ce.Thm_Ning2026AFK_thm4_i_ii
import Theorems.hex_e0.hex_f3.Thm_Ning2026AFK_thm4_ii_iii
import Theorems.hex_69.hex_9e.Thm_Ning2026AFK_thm4_iii_i

set_option autoImplicit false

open Ning2026AFK

theorem solution (k : ℕ) (hk : 3 ≤ k) :
    ((∀ r : ℕ, 1 ≤ r → davenport k r = r * (k - 1) + 1) ↔ AFKMulti k) ∧
      (AFKMulti k ↔ AFKBip k) := by
  have h12 : (∀ r : ℕ, 1 ≤ r → davenport k r = r * (k - 1) + 1) → AFKMulti k :=
    Ning2026AFK.thm4_i_ii k
  have h23 : AFKMulti k → AFKBip k :=
    Ning2026AFK.thm4_ii_iii k
  have h31 : AFKBip k → ∀ r : ℕ, 1 ≤ r → davenport k r = r * (k - 1) + 1 :=
    Ning2026AFK.thm4_iii_i k hk
  exact ⟨⟨h12, fun h => h31 (h23 h)⟩, ⟨h23, fun h => h12 (h31 h)⟩⟩
