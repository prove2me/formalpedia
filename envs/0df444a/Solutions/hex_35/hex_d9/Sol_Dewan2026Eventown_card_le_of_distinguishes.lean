-- Prove2me | solution 1 for Dewan2026Eventown.card_le_of_distinguishes
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-13T15:02:49.155907+00:00
-- url     : https://prove2.me/submissions/9a999a26-d83c-4135-8dbe-8bc8c6ccdbc0

import Definitions.hex_d2.hex_b8.Def_Dewan2026Eventown_Defs
import Mathlib
open Dewan2026Eventown

open Finset

theorem solution {n : ℕ} {F : Finset (Finset (Fin n))} {S : Finset (Fin n)}
    (h : Distinguishes F S) : F.card ≤ 2 ^ S.card := by
  have hinj : Set.InjOn (fun A : Finset (Fin n) => A ∩ S) F := fun A hA B hB hAB => h A hA B hB hAB
  calc F.card = (F.image (fun A => A ∩ S)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ S.powerset.card := Finset.card_le_card (by
        intro x hx; simp only [Finset.mem_image] at hx; obtain ⟨A, _, rfl⟩ := hx
        exact Finset.mem_powerset.mpr Finset.inter_subset_right)
    _ = 2 ^ S.card := Finset.card_powerset S


