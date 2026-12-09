-- Prove2me | solution 1 for ExtComplexityCore.exists_pos_of_sumFin_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:40:18.397418+00:00
-- url     : https://prove2.me/submissions/d6f84184-9523-42ef-ba47-7b5787a580a2

import Definitions.hex_79.hex_23.Def_ExtComplexityCore_8C4VPT

open ExtComplexityCore

theorem solution {r : Nat} (f : Fin r → Int)
    (hnn : ∀ k, 0 ≤ f k) (hpos : 0 < sumFin f) : ∃ k : Fin r, 0 < f k := by
  induction r with
  | zero => unfold sumFin at hpos; omega
  | succ r ih =>
    unfold sumFin at hpos
    by_cases hlast : 0 < f (Fin.last r)
    · exact ⟨Fin.last r, hlast⟩
    · have hfl := hnn (Fin.last r)
      have hpre : 0 < sumFin (fun k : Fin r => f k.castSucc) := by omega
      rcases ih (fun k => f k.castSucc) (fun k => hnn k.castSucc) hpre with ⟨k, hk⟩
      exact ⟨k.castSucc, hk⟩
