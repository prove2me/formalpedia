-- Prove2me | Definitions.hex_f6.hex_44.Def_COMPAT
-- name    : COMPAT
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T02:51:59.688387+00:00
-- url     : https://prove2.me/theorems/f644229f-05c1-50e7-82d6-ac59681eaa69
-- title:
--   RSBounds mobius003 port COMPAT
-- statement:
--   Mechanical port of 0 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f ::

import Mathlib

/-! 兼容层：RSBounds pin 的 mathlib 有、平台 mathlib 已改名的引理薄封装（只实例化到 ℝ）。 -/

theorem ite_eq_left {ι : Sort*} {c : Prop} [Decidable c] (h : c) (t e : ι) :
    (if c then t else e) = t := if_pos h

theorem ite_eq_right {ι : Sort*} {c : Prop} [Decidable c] {t e : ι} (h : ¬c) :
    (if c then t else e) = e := if_neg h

namespace Finset
theorem prod_le_prod₀ {α : Type*} {s : Finset α} {f g : α → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (h : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := Finset.prod_le_prod hf h
end Finset


