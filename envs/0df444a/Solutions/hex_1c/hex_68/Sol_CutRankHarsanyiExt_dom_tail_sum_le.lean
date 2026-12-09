-- Prove2me | solution 1 for CutRankHarsanyiExt.dom_tail_sum_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:58:21.640476+00:00
-- url     : https://prove2.me/submissions/2429964c-6ef3-49c4-bba3-186825c3dd6a

import Definitions.hex_eb.hex_cb.Def_CutRankHarsanyiExt_94TSDS
import Theorems.hex_0b.hex_76.Thm_CutRankHarsanyiExt_dom_sumInt_le

open CutRankHarsanyiExt CutRankHarsanyiExt.ZPhi

theorem solution :
    ∀ (k : Nat) (p q : List Int), Dom p q →
      sumInt q - takeSum k q ≤ sumInt p - takeSum k p
  | 0, p, q, hdom => by
      simp only [takeSum, Int.sub_zero]
      exact dom_sumInt_le p q hdom
  | _ + 1, [], [], _ => Int.le_refl 0
  | k + 1, a :: as, b :: bs, ⟨_, hdom⟩ => by
      have ih := solution k as bs hdom
      simp only [sumInt, takeSum]
      omega
  | _ + 1, [], _ :: _, h => False.elim h
  | _ + 1, _ :: _, [], h => False.elim h
