-- Prove2me | solution 1 for YangMillsClassGapCore.lemma37_central_prefix_reduction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:32:14.531425+00:00
-- url     : https://prove2.me/submissions/89222470-7748-48bd-9d52-385e9ce46aa4

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S
import Theorems.hex_cc.hex_90.Thm_YangMillsClassGapCore_lemma37_prefix_shift_conjugacy

open YangMillsClassGapCore

theorem solution {G α : Type} (grp : GroupOps G)
    (f : G → α) (hcentral : ∀ u q, f (conj grp u q) = f q)
    (g h a1 b1 y : G) :
    f (annularWord grp (conj grp a1 g) (conj grp b1 h)
        (grp.mul (grp.mul (grp.inv a1) y) b1))
    = f (annularWord grp g h y) := by
  rw [lemma37_prefix_shift_conjugacy]
  exact hcentral a1 (annularWord grp g h y)
