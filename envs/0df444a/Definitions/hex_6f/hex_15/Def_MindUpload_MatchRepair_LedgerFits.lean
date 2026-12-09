-- Prove2me | Definitions.hex_6f.hex_15.Def_MindUpload_MatchRepair_LedgerFits
-- name    : MindUpload_MatchRepair_LedgerFits
-- status  : Definition
-- author  : @Secousses
-- created : 2026-12-09T18:30:50.246947+00:00
-- url     : https://prove2.me/theorems/6f157109-b295-557f-9fc2-4a758b1ac790
-- title:
--   Match-repair ledger and additive-fit predicates
-- statement:
--   A ledger is a record of six rational swap contrasts $p,q,r,s,t,u$ for the pairs $12,34,13,24,14,23$ of four individuals, in that order. A ledger $v$ fits the signed additive model when there exist rationals $a,b,c,d$ such that $p=a+b$, $q=c+d$, $r=a+c$, $s=b+d$, $t=a+d$ and $u=b+c$, that is, each contrast has the form $g_i+g_j$ for individual contributions $g_i$. Two ledgers are near when they differ in at most one entry. The candidate repairs of a reported ledger $v$ are obtained by grouping the entries into $(p,q)$, $(r,s)$ and $(t,u)$: for each group, if the two other group sums agree at $S$, keep the other four entries and replace either entry of the group by $S$ minus its partner. This module defines the ledger record together with the fit, nearness and candidate-repair predicates used by the exact single-swap repair theorem.
-- source:
--   https://mind-upload.com/validation.html

import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MindUpload.MatchRepair

structure Ledger where
  p : ℚ
  q : ℚ
  r : ℚ
  s : ℚ
  t : ℚ
  u : ℚ

def Fits (v : Ledger) : Prop :=
  ∃ a b c d : ℚ, v.p = a+b ∧ v.q = c+d ∧ v.r = a+c ∧
    v.s = b+d ∧ v.t = a+d ∧ v.u = b+c

def Near (v w : Ledger) : Prop :=
  (∃ x, w = { v with p := x }) ∨ (∃ x, w = { v with q := x }) ∨
  (∃ x, w = { v with r := x }) ∨ (∃ x, w = { v with s := x }) ∨
  (∃ x, w = { v with t := x }) ∨ (∃ x, w = { v with u := x })

def Candidates (v w : Ledger) : Prop :=
  (v.r + v.s = v.t + v.u ∧
    (w = { v with p := v.r + v.s - v.q } ∨
     w = { v with q := v.r + v.s - v.p })) ∨
  (v.p + v.q = v.t + v.u ∧
    (w = { v with r := v.p + v.q - v.s } ∨
     w = { v with s := v.p + v.q - v.r })) ∨
  (v.p + v.q = v.r + v.s ∧
    (w = { v with t := v.p + v.q - v.u } ∨
     w = { v with u := v.p + v.q - v.t }))

end MindUpload.MatchRepair


