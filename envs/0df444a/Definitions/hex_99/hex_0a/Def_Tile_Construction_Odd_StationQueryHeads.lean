-- Prove2me | Definitions.hex_99.hex_0a.Def_Tile_Construction_Odd_StationQueryHeads
-- name    : Tile_Construction_Odd_StationQueryHeads
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:10:25.658306+00:00
-- url     : https://prove2.me/theorems/990adb11-6825-4f88-ad5a-11e91d875434
-- title:
--   Tile.Construction.Odd.StationQueryHeads
-- statement:
--   Definitions of `Tile.Construction.Odd.StationQueryHeads`.
--
--   Definition layer of module `Tile.Construction.Odd.StationQueryHeads` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Odd/StationQueryHeads.lean

/-
Source-derived private CHAIN query exclusion for Z10B odd stations.
Source pin: xiangyazi24/tile 602169ee54d048f09a847608ecbe0583af7a88be.
No stock enumeration is used.
-/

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
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Tile.Construction.Odd.StationPrivateExclusion

/-- The four exact installed CHAIN query heads. This helper does not replace
any production label type, tile generator, or family. -/
inductive QueryHead where
  | workingReset | periodicReturn | directReturn | oddSeal

def QueryHead.text : QueryHead → String
  | .workingReset => "c43-r1-Q6SER-working-reset["
  | .periodicReturn => "c43-r1-Q6SER-periodic-return["
  | .directReturn => "c43-r1-Q6SER-direct-return["
  | .oddSeal => "c43-r1-Q6SEAL-odd["

def QueryHead.qtail : QueryHead → String
  | .workingReset => "6SER-working-reset["
  | .periodicReturn => "6SER-periodic-return["
  | .directReturn => "6SER-direct-return["
  | .oddSeal => "6SEAL-odd["

/-- Literal prefix categories proved from the production serializer below. -/
inductive SpellingHead where
  | north | down | guide | reset | edge | ser | double | seal

def SpellingHead.text : SpellingHead → String
  | .north => "c43-r1-n"
  | .down => "z"
  | .guide => "c43-r1-g"
  | .reset => "c43-r1-r"
  | .edge => "c43-r1-e"
  | .ser => "c43-r1-Q6SER["
  | .double => "c43-r1-Q6SER-double-"
  | .seal => "c43-r1-Q6SEAL-mark["

def SpellingHead.cut (h : SpellingHead) (q : QueryHead) : Nat :=
  match h with
  | .down => 0
  | .ser => match q with
    | .oddSeal => 11
    | _ => 12
  | .double => match q with
    | .oddSeal => 11
    | .directReturn => 14
    | _ => 13
  | .seal => match q with
    | .oddSeal => 14
    | _ => 11
  | _ => 7

def spellingHeadSepCheck (h : SpellingHead) (q : QueryHead) : Bool :=
  decide (h.cut q < h.text.toList.length ∧
    h.cut q < q.text.toList.length ∧
    h.text.toList[h.cut q]? ≠ q.text.toList[h.cut q]?)

end Tile.Construction.Odd.StationPrivateExclusion


