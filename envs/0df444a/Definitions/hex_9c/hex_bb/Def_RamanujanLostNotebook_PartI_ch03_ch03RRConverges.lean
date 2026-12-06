-- Prove2me | Definitions.hex_9c.hex_bb.Def_RamanujanLostNotebook_PartI_ch03_ch03RRConverges
-- name    : RamanujanLostNotebook_PartI_ch03_ch03RRConverges
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:17:31.560715+00:00
-- url     : https://prove2.me/theorems/9cbbbbf2-05f9-4667-bfdc-8358c5c41b53
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 3: ch03RRConverges
-- statement:
--   Convergence of the finite normalized Rogers fractions to F(q). This is a
--   conclusion-side obligation, never a premise hiding the continued fraction's
--   existence. The sequence starts at the empty normalized convergent 1.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3.

import Mathlib
import Definitions.hex_2c.hex_db.Def_RamanujanLostNotebook_PartI_ch03_ch03Convergent
import Definitions.hex_c9.hex_70.Def_RamanujanLostNotebook_PartI_ch03_ch03RRF

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Convergence of the finite normalized Rogers fractions to F(q). This is a
conclusion-side obligation, never a premise hiding the continued fraction's
existence. The sequence starts at the empty normalized convergent 1. -/
def ch03RRConverges (q : ℂ) : Prop :=
  Filter.Tendsto (ch03Convergent (fun k : ℕ => q ^ k)) Filter.atTop (nhds (ch03RRF q))

end RamanujanLostNotebook.PartI

end


