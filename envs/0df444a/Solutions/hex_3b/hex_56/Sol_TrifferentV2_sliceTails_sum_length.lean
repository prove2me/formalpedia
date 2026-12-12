-- Prove2me | solution 1 for TrifferentV2.sliceTails_sum_length
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:32:09.371563+00:00
-- url     : https://prove2.me/submissions/89041cc9-17eb-466a-9669-58fa1e661492

import Definitions.hex_75.hex_a9.Def_TrifferentV2_9S3TDX
import Theorems.hex_db.hex_03.Thm_TrifferentV2_fin3_elim

open TrifferentV2 TrifferentV2.F9

theorem solution (n : Nat) (C : List Word)
    (hlen : ∀ x ∈ C, x.length = n + 1) :
    (sliceTails 0 C).length + (sliceTails 1 C).length + (sliceTails 2 C).length = C.length := by
  induction C with
  | nil => simp [sliceTails]
  | cons u us ih =>
    have hu : u.length = n + 1 := hlen u (by simp)
    have ih' := ih (fun x hx => hlen x (by simp [hx]))
    cases u with
    | nil => simp at hu
    | cons c ws =>
      have hstep : ∀ c' : Sym,
          (sliceTails 0 ((c' :: ws) :: us)).length +
          (sliceTails 1 ((c' :: ws) :: us)).length +
          (sliceTails 2 ((c' :: ws) :: us)).length = ((c' :: ws) :: us).length := by
        apply fin3_elim
        · simp only [sliceTails, List.filterMap_cons, List.length_cons] at ih' ⊢
          simp at ih' ⊢; omega
        · simp only [sliceTails, List.filterMap_cons, List.length_cons] at ih' ⊢
          simp at ih' ⊢; omega
        · simp only [sliceTails, List.filterMap_cons, List.length_cons] at ih' ⊢
          simp at ih' ⊢; omega
      exact hstep c
