-- Prove2me | solution 1 for LangtonsAnt.farKids_sound
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:38:22.253114+00:00
-- url     : https://prove2.me/submissions/364d2520-bfbd-428c-b036-8df087b41d36

import Definitions.hex_e8.hex_b9.Def_LangtonsAnt_ThreeCells
import Theorems.hex_a8.hex_cf.Thm_LangtonsAnt_crunFast_blank_pos
import Theorems.hex_9c.hex_66.Thm_LangtonsAnt_leafKids_sound

open LangtonsAnt in
theorem solution {j : Nat} {g : List Int} {kids : List Box} (hk : farKids j g = some kids)
    (hkids : ∀ K, K ∈ kids → ∀ ρ t, FirstAt (boxAt K ρ) t → Closed 1 (boxAt K ρ) (t + 1)) (n : Nat) :
    ∀ t, FirstAt [bpos (P * 141 + j) + Cell.nsmul n Drift.mm.vec] t →
      Closed 2 [bpos (P * 141 + j) + Cell.nsmul n Drift.mm.vec] (t + 1) := by
  unfold farKids at hk
  cases hl : readLine g with
  | none => rw [hl] at hk; exact absurd hk (by simp)
  | some x =>
    obtain ⟨l, r⟩ := x
    rw [hl] at hk
    dsimp only at hk
    cases hu : readUses l.ds.length r with
    | none => rw [hu] at hk; exact absurd hk (by simp)
    | some y =>
      obtain ⟨us, r'⟩ := y
      rw [hu] at hk
      dsimp only at hk
      by_cases hfit : leafFits 1 [((crunFast (P * 141 + j) (initC [])).pos, [Drift.mm.vec])] l us = true
      · rw [if_pos hfit] at hk
        have key := leafKids_sound hfit hk hkids (fun _ => n)
        have ebox : boxAt [((crunFast (P * 141 + j) (initC [])).pos, [Drift.mm.vec])] (fun _ => n)
            = [bpos (P * 141 + j) + Cell.nsmul n Drift.mm.vec] := by
          show [(crunFast (P * 141 + j) (initC [])).pos + (Cell.nsmul n Drift.mm.vec + ⟨0, 0⟩)]
            = [bpos (P * 141 + j) + Cell.nsmul n Drift.mm.vec]
          rw [kd_add_zero, crunFast_blank_pos]
        rw [ebox] at key
        exact key
      · rw [if_neg hfit] at hk
        exact absurd hk (by simp)
