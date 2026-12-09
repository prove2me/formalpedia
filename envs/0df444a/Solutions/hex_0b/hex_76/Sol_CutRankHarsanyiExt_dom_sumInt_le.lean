-- Prove2me | solution 1 for CutRankHarsanyiExt.dom_sumInt_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:58:10.05526+00:00
-- url     : https://prove2.me/submissions/01d051c0-4eb4-413d-946f-2caee76c6413

import Definitions.hex_eb.hex_cb.Def_CutRankHarsanyiExt_94TSDS

open CutRankHarsanyiExt CutRankHarsanyiExt.ZPhi

theorem solution : ∀ p q : List Int, Dom p q → sumInt q ≤ sumInt p
  | [], [], _ => Int.le_refl 0
  | a :: as, b :: bs, ⟨hab, hdom⟩ => by
      have ih := solution as bs hdom
      simp only [sumInt]
      omega
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h
