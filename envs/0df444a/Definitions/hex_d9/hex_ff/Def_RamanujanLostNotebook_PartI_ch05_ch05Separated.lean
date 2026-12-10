-- Prove2me | Definitions.hex_d9.hex_ff.Def_RamanujanLostNotebook_PartI_ch05_ch05Separated
-- name    : RamanujanLostNotebook_PartI_ch05_ch05Separated
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T06:50:52.655531+00:00
-- url     : https://prove2.me/theorems/d9ff525e-87b4-4de7-9e49-d14281ca9ea1
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 5: ch05Separated
-- statement:
--   A finite subset of integer indices has gaps at least two. Increasingly sorting a subset recovers exactly one of the vectors in Aₙ or Bₙ, p.126; no vector is counted twice.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 5.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- A finite subset of integer indices has gaps at least two. Increasingly sorting a subset recovers exactly one of the vectors in Aₙ or Bₙ, p.126; no vector is counted twice. -/
def ch05Separated (s : Finset ℕ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i < j → i + 2 ≤ j

end RamanujanLostNotebook.PartI

end


