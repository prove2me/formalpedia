-- Prove2me | solution 1 for Lu2026OA.example_nine
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T00:43:51.199664+00:00
-- url     : https://prove2.me/submissions/e4b86166-ca6b-41b5-8789-e8aa027a576d

import Definitions.hex_75.hex_d3.Def_Lu2026OA_Defs
import Mathlib
open Lu2026OA

theorem solution :
    IsAdmissible (closeRS 9 {mkQ 9 0 1 (-1) 0, mkQ 9 2 3 10 8, mkQ 9 4 8 20 6, mkQ 9 6 22 12 8,
      mkQ 9 9 11 14 1}) ∧
    IsAdmissible (closeRS 15 {mkQ 15 0 1 (-1) 0, mkQ 15 17 18 11 2, mkQ 15 15 37 10 14,
      mkQ 15 12 26 14 14, mkQ 15 21 29 7 10, mkQ 15 22 9 25 0, mkQ 15 4 13 39 2,
      mkQ 15 2 3 5 0}) := by
  have adm_of : ∀ {G : Type} [AddCommGroup G] [DecidableEq G] (L : Finset (Quad G)),
      (∀ e : Fin 11, ∀ y : G, (L.filter (fun q => form e q = y)).card = 1) → IsAdmissible L := by
    intro G _ _ L h e y
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (h e y)
    have ha' : a ∈ L.filter (fun q => form e q = y) := by rw [ha]; exact Finset.mem_singleton_self a
    rw [Finset.mem_filter] at ha'
    refine ⟨a, ha', fun q hq => ?_⟩
    have : q ∈ L.filter (fun q => form e q = y) := Finset.mem_filter.mpr hq
    rw [ha] at this; exact Finset.mem_singleton.mp this
  set_option maxRecDepth 100000 in
  exact ⟨adm_of _ (by decide +kernel), adm_of _ (by decide +kernel)⟩


