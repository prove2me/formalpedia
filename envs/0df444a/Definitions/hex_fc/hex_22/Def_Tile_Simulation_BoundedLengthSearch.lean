-- Prove2me | Definitions.hex_fc.hex_22.Def_Tile_Simulation_BoundedLengthSearch
-- name    : Tile_Simulation_BoundedLengthSearch
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:13:25.180367+00:00
-- url     : https://prove2.me/theorems/fc22fe73-2f66-4143-9ead-541e8d26c61f
-- title:
--   Tile.Simulation.BoundedLengthSearch
-- statement:
--   Primitive recursive least-length search over finite sequences.
--
--   Definition layer of module `Tile.Simulation.BoundedLengthSearch` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Simulation/BoundedLengthSearch.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Computability.Primrec.List

namespace Tile

namespace Simulation

namespace BoundedLengthSearch

/-- The least `k < m` with `P k`, by primitive recursion on `m`. -/
def firstBelow (P : ℕ → Bool) (m : ℕ) : Option ℕ :=
  Nat.rec (motive := fun _ => Option ℕ) none
    (fun k acc => Option.casesOn (motive := fun _ => Option ℕ) acc
      (bif P k then some k else none) some) m

/-- Bounded existential. -/
def anyBelow (P : ℕ → Bool) (m : ℕ) : Bool := (firstBelow P m).isSome

/-- The `j`-th base-`A` digit of `idx`. -/
def seqAt (A idx j : ℕ) : ℕ := idx / A ^ j % A

/-- The least admissible length with its least admissible index. -/
def leastLength (A Lmax : ℕ) (valid : ℕ → ℕ → Bool) : Option (ℕ × ℕ) :=
  Option.casesOn (motive := fun _ => Option (ℕ × ℕ))
    (firstBelow (fun len => anyBelow (valid len) (A ^ len)) (Lmax + 1)) none
    fun len => (firstBelow (valid len) (A ^ len)).map fun idx => (len, idx)

end BoundedLengthSearch

end Simulation

end Tile


