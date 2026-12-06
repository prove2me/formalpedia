-- Prove2me | Definitions.hex_ef.hex_73.Def_Tile_Construction_Passes_Delay_NorthSupportSpelling
-- name    : Tile_Construction_Passes_Delay_NorthSupportSpelling
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:51:59.031992+00:00
-- url     : https://prove2.me/theorems/ef7359e0-d340-4f3b-af5e-d1943c2795dd
-- title:
--   Tile.Construction.Passes.Delay.NorthSupportSpelling
-- statement:
--   Constructor discriminants for source north-port spellings. The parser.
--
--   Definition layer of module `Tile.Construction.Passes.Delay.NorthSupportSpelling` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/NorthSupportSpelling.lean

import Definitions.hex_1c.hex_27.Def_Tile_Construction_Passes_Lift_Lft1Store_grp
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Std.Data.String.ToNat

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralNorthSpellingTags

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

/-- Source constructor names, excluding all state and transition payloads. -/
def portTag : NorthPort → String
  | .lo .. => "lo" | .ln .. => "ln" | .bi .. => "bi" | .cp .. => "cp"
  | .branch .. => "branch" | .q .. => "q" | .d .. => "d" | .sa .. => "sa"
  | .store .. => "store" | .northPath .. => "np"
  | .evenJog .. => "even-jog" | .evenDrop .. => "even-drop"
  | .oddRepair .. => "odd-repair" | .returnPath .. => "return"
  | .bridge .. => "bridge"

/-- The north17 header is21 characters; a base header contributes five more.
Only the constructor token preceding its opening bracket is read. -/
def spellingTag (s : String) : List Char :=
  let rest := s.toList.drop 21
  if rest.take 4 = "base".toList then
    (rest.drop 5).takeWhile (fun c => c != '[')
  else "bridge".toList

end Tile.Construction.Passes.Delay.StructuralNorthSpellingTags

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralNorthSpellingFields

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.SpellingFields

end Tile.Construction.Passes.Delay.StructuralNorthSpellingFields

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralNorthSpellingInj

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralNorthSpellingTags

open Tile.Construction.Passes.Delay.SpellingFields

end Tile.Construction.Passes.Delay.StructuralNorthSpellingInj

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralNorthSpellingInj

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

end Tile.Construction.Passes.Delay.StructuralNorthSpellingInj


