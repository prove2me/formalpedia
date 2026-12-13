-- Prove2me | Definitions.hex_71.hex_51.Def_RSCOMPAT4
-- name    : RSCOMPAT4
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T02:31:18.678754+00:00
-- url     : https://prove2.me/theorems/71516593-d596-5104-bac7-9b7e58487c10
-- title:
--   RSBounds mobius003 port RSCOMPAT4
-- statement:
--   Mechanical port of 0 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming. compat: sum_apply 形式修正
-- source:
--   Garald1/RSBounds @ 82d7a55f ::

import Mathlib

/-- Pointwise form of a finite sum of functions: `(∑ i ∈ s, F i) = fun x => ∑ i ∈ s, F i x`.
Used to reconcile `IntervalIntegrable.sum`'s function-level conclusion with the
lambda-wrapped goal form. -/
theorem finsum_lam_apply {ι : Type*} {α : Type*} {β : Type*} [AddCommMonoid β]
    (s : Finset α) (F : α → (ι → β)) : (∑ i ∈ s, F i) = fun x => ∑ i ∈ s, F i x := by
  funext x
  simp only [Finset.sum_apply]


