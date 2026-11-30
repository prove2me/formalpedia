-- Prove2me | solution 1 for Domain.Recursive.RecDecidable.em
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:59:54.97972+00:00
-- url     : https://prove2.me/submissions/e8b6426c-be86-42d5-855a-5b44985f7b44

import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.List.Basic
import Mathlib.Computability.Partrec
import Mathlib.Tactic.Ring
import Definitions.hex_70.hex_0a.Def_Scott1980_Neighborhood_Exercise722Regular
import Definitions.hex_0c.hex_5b.Def_Scott1980_Neighborhood_Exercise722Decide
import Definitions.hex_ae.hex_f5.Def_Scott1980_Neighborhood_Exercise722Equiv
import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive

set_option autoImplicit true
open Domain Domain.Recursive
namespace Domain.Recursive
namespace RecDecidable
theorem _root_.solution {p : ℕ → Prop} (hp : RecDecidable p) (n : ℕ) : p n ∨ ¬ p n := by
  obtain ⟨f, _, hfe⟩ := hp
  rcases Nat.decEq (f n) 1 with h | h
  · exact Or.inr (fun hp => h ((hfe n).mp hp))
  · exact Or.inl ((hfe n).mpr h)
end RecDecidable
end Domain.Recursive
