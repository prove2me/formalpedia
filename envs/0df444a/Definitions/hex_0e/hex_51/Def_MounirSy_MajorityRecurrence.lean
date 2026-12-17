-- Prove2me | Definitions.hex_0e.hex_51.Def_MounirSy_MajorityRecurrence
-- name    : MounirSy_MajorityRecurrence
-- status  : Definition
-- author  : @NeedMoCompute
-- created : 2026-12-17T19:20:59.81649+00:00
-- url     : https://prove2.me/theorems/0e515ef8-d863-5d62-884a-2e82b67d83c6
-- title:
--   Binary grids, half-counts and generating series for A183304
-- statement:
--   In a three-column binary array each cell agrees with at most half its existing orthogonal neighbors. Write $a_n$ for the integer quotient of the number of such arrays by two, including $a_0=0$.
-- source:
--   https://github.com/MounirSY4/mathematical-research/blob/325106c7574c879bc8d9bcb8e0bad9064581dd7b/results/004-majority-arrays/MajorityArrays.lean#L23-L275

-- Mounir Sy directed this work with OpenAI Codex.
-- https://github.com/MounirSY4/mathematical-research/blob/325106c7574c879bc8d9bcb8e0bad9064581dd7b/results/004-majority-arrays/MajorityArrays.lean


import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section

namespace MajorityArrays
open scoped Classical
open PowerSeries
abbrev Row := Bool × Bool × Bool
end MajorityArrays

namespace MajorityArrays
open scoped Classical
open PowerSeries
abbrev Grid (n : ℕ) := Fin n → Row
end MajorityArrays

namespace MajorityArrays
open scoped Classical
open PowerSeries
def passes (bit : Bool) (neighbors : List Bool) : Bool :=
  decide (2 * neighbors.count bit ≤ neighbors.length)
end MajorityArrays

namespace MajorityArrays
open scoped Classical
open PowerSeries
def vertical (u w : Option Row) (get : Row → Bool) : List Bool :=
  (u.map get).toList ++ (w.map get).toList
end MajorityArrays

namespace MajorityArrays
open scoped Classical
open PowerSeries
def legal (u : Option Row) (v : Row) (w : Option Row) : Bool :=
  passes v.1 (v.2.1 :: vertical u w (·.1)) &&
  passes v.2.1 (v.1 :: v.2.2 :: vertical u w (·.2.1)) &&
  passes v.2.2 (v.2.1 :: vertical u w (·.2.2))
end MajorityArrays

namespace MajorityArrays
open scoped Classical
open PowerSeries
def above {n : ℕ} (pre : Option Row) (g : Grid n) (i : Fin n) : Option Row :=
  if 0 < i.val then some (g ⟨i.val - 1, by omega⟩) else pre
end MajorityArrays

namespace MajorityArrays
open scoped Classical
open PowerSeries
def below {n : ℕ} (g : Grid n) (i : Fin n) : Option Row :=
  if h : i.val + 1 < n then some (g ⟨i.val + 1, h⟩) else none
end MajorityArrays

namespace MajorityArrays
open scoped Classical
open PowerSeries
def ValidFrom {n : ℕ} (pre : Option Row) (g : Grid n) : Prop :=
  ∀ i, legal (above pre g i) (g i) (below g i) = true
end MajorityArrays

namespace MajorityArrays
open scoped Classical
open PowerSeries
def rawCount (n : ℕ) : ℕ :=
  (Finset.univ.filter fun g : Grid n => ValidFrom none g).card
end MajorityArrays

namespace MajorityArrays
open scoped Classical
open PowerSeries
/-- At positive heights the division is exact. At zero we take the integer quotient. -/
def a (n : ℕ) : ℕ := rawCount n / 2
end MajorityArrays

namespace MajorityArrays
open scoped Classical
open PowerSeries
def base : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | n+3 => 2 * base (n+2) + base n
end MajorityArrays

namespace MajorityArrays
open scoped Classical
open PowerSeries
def diff (n : ℕ) : ℕ := base (n+1) - base n
end MajorityArrays

namespace MajorityArrays
open scoped Classical
open PowerSeries
def series (s : ℕ → ℕ) : PowerSeries ℤ := PowerSeries.mk fun n => (s n : ℤ)
end MajorityArrays

end


