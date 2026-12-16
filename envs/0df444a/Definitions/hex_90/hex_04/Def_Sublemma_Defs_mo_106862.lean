-- Prove2me | Definitions.hex_90.hex_04.Def_Sublemma_Defs_mo_106862
-- name    : Sublemma_Defs_mo_106862
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-16T20:19:40.432485+00:00
-- url     : https://prove2.me/theorems/9004a4b2-c55e-541a-a671-dd0fa9880918
-- title:
--   Definitions for A truncated grid cover can miss a finite-area set
-- statement:
--   Supporting definitions for A truncated grid cover can miss a finite-area set.
-- source:
--   https://mathoverflow.net/questions/106862

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Sublemma.Defs.mo_106862
namespace Problem

def evalPoly2 (p : List (ℤ × ℕ × ℕ)) (z : ℝ × ℝ) : ℝ :=
  (p.map (fun t => (t.1 : ℝ) * z.1 ^ t.2.1 * z.2 ^ t.2.2)).sum

def semialgSet (P : List (List (ℤ × ℕ × ℕ))) : Set (ℝ × ℝ) :=
  {z : ℝ × ℝ | ∀ p ∈ P, 0 ≤ evalPoly2 p z}

def gridCube (k : ℕ) (i j : ℤ) : Set (ℝ × ℝ) :=
  Set.Icc ((i : ℝ) / (k : ℝ)) (((i + 1 : ℤ) : ℝ) / (k : ℝ)) ×ˢ
  Set.Icc ((j : ℝ) / (k : ℝ)) (((j + 1 : ℤ) : ℝ) / (k : ℝ))

def truncatedGridCover (S : Set (ℝ × ℝ)) (k : ℕ) : Set (ℝ × ℝ) :=
  ⋃ (i ∈ Finset.Ico (-(k : ℤ) ^ 2) ((k : ℤ) ^ 2))
    (j ∈ Finset.Ico (-(k : ℤ) ^ 2) ((k : ℤ) ^ 2))
    (_ : (S ∩ gridCube k i j).Nonempty),
    gridCube k i j

end Problem

open Problem
end Sublemma.Defs.mo_106862


