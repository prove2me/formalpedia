-- Prove2me | solution 1 for CutRankHarsanyiExt.chain_implies_dom
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:58:55.055251+00:00
-- url     : https://prove2.me/submissions/0184b732-cc14-4dfa-a39d-5b9f634860e9

import Definitions.hex_eb.hex_cb.Def_CutRankHarsanyiExt_94TSDS

open CutRankHarsanyiExt CutRankHarsanyiExt.ZPhi

theorem solution : ∀ x y : List Int, ChainInterlace x y → Dom x y
  | [], [], _ => trivial
  | [_], [_], ⟨_, hyx⟩ => ⟨hyx, trivial⟩
  | _ :: x2 :: xs, _ :: y2 :: ys, ⟨hy1x1, _, hrest⟩ =>
      ⟨hy1x1, solution (x2 :: xs) (y2 :: ys) hrest⟩
  | [], _ :: _, h => False.elim h
  | [_], [], h => False.elim h
  | _ :: _ :: _, [], h => False.elim h
  | [_], _ :: _ :: _, h => False.elim h
  | _ :: _ :: _, [_], h => False.elim h
