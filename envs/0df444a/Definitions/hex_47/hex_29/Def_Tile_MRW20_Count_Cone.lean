-- Prove2me | Definitions.hex_47.hex_29.Def_Tile_MRW20_Count_Cone
-- name    : Tile_MRW20_Count_Cone
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:10:11.14354+00:00
-- url     : https://prove2.me/theorems/4729e4a0-04f9-4ac7-b03d-455c448fe43f
-- title:
--   Tile.MRW20.Count.Cone
-- statement:
--   MRW20 Theorem 4.6: the cone count over first-occurrence classes.
--
--   Definition layer of module `Tile.MRW20.Count.Cone` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/MRW20/Count/Cone.lean

import Definitions.hex_41.hex_f3.Def_Tile_MRW20_Count_Capacity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Finset.Sort

namespace Tile

namespace MRW20

open Finset

/-- **Row 45** (mrw. 2605–2607): the printed constant `(4|T|)^(4|T|+1)(4|σ|+6)`. -/
def theorem46Bound (t s : ℕ) : ℕ := (4 * t) ^ (4 * t + 1) * (4 * s + 6)

section Cone

variable {C : Type*}

/-- **Row 45b.** A good column: inside `[a, X]` and not exceptional. -/
def GoodColumn (a X : ℕ) (E : Finset ℕ) (x : ℕ) : Prop := a ≤ x ∧ x ≤ X ∧ x ∉ E

/-- **Row 45b** (mrw. 2612–2620, S14).  `x` is the first good column of its class. -/
def IsFirstOccurrence (a X : ℕ) (E : Finset ℕ) (cls : ℕ → C) (x : ℕ) : Prop :=
  GoodColumn a X E x ∧ ∀ y, a ≤ y → y < x → y ∉ E → cls y ≠ cls x

/-- **Row 44 input** (mrw. 2580–2584): two good columns `x < y` of one class whose heights
do not decrease. -/
def ClassRepeat (a X : ℕ) (E : Finset ℕ) (cls : ℕ → C) (h : ℕ → ℕ) : Prop :=
  ∃ x y, GoodColumn a X E x ∧ GoodColumn a X E y ∧ x < y ∧ cls x = cls y ∧ h x ≤ h y

/-- **Row 45c** (mrw. 2626–2632, Case 1): a first occurrence outside the cone
`h ≤ 4t²(x + 4s + 6)`. -/
def TallFirstOccurrence (t s a X : ℕ) (E : Finset ℕ) (cls : ℕ → C) (h : ℕ → ℕ) : Prop :=
  ∃ x, IsFirstOccurrence a X E cls x ∧ 4 * t ^ 2 * (x + 4 * s + 6) < h x

variable {a X : ℕ} {E : Finset ℕ} {cls : ℕ → C} {h : ℕ → ℕ}

end Cone

end MRW20

end Tile


