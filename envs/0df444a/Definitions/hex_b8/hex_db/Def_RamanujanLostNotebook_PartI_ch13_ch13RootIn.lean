-- Prove2me | Definitions.hex_b8.hex_db.Def_RamanujanLostNotebook_PartI_ch13_ch13RootIn
-- name    : RamanujanLostNotebook_PartI_ch13_ch13RootIn
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:22:52.518671+00:00
-- url     : https://prove2.me/theorems/b8db3277-e213-42eb-99f1-7b14630c0e0c
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 13: ch13RootIn
-- statement:
--   Select a real zero in an open interval if one exists, and return zero otherwise.
--   Every advertised zero theorem proves existence and uniqueness in the interval, so
--   this fallback is never used on its domain. Selection itself asserts no root fact.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Select a real zero in an open interval if one exists, and return zero otherwise.
Every advertised zero theorem proves existence and uniqueness in the interval, so
this fallback is never used on its domain. Selection itself asserts no root fact. -/
def ch13RootIn (f : ℂ → ℂ) (lo hi : ℝ) : ℝ :=
  by
    classical
    exact if h : ∃ x : ℝ, lo < x ∧ x < hi ∧ f (x : ℂ) = 0 then Classical.choose h else 0

end RamanujanLostNotebook.PartI

end


