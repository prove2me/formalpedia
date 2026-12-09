-- Prove2me | solution 1 for YangMillsClassGapCore.sumFin_le_sumFin
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:32:31.210842+00:00
-- url     : https://prove2.me/submissions/151188fd-1dd9-4fc9-8127-0a4caa8ba9f1

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S

open YangMillsClassGapCore

theorem solution : ∀ (n : Nat) (f g : Fin n → Int),
    (∀ i, f i ≤ g i) → sumFin n f ≤ sumFin n g
  | 0, _, _, _ => Int.le_refl 0
  | n + 1, f, g, h => by
      have ih := solution n (fun i => f i.castSucc) (fun i => g i.castSucc)
        (fun i => h i.castSucc)
      have hl := h (Fin.last n)
      simp only [sumFin]
      omega
