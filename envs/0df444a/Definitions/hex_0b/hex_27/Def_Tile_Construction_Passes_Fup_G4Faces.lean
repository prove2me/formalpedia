-- Prove2me | Definitions.hex_0b.hex_27.Def_Tile_Construction_Passes_Fup_G4Faces
-- name    : Tile_Construction_Passes_Fup_G4Faces
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T00:13:38.165795+00:00
-- url     : https://prove2.me/theorems/0b2749cd-9b32-4ab9-a4e8-bfc96a3b9829
-- title:
--   Tile.Construction.Passes.Fup.G4Faces
-- statement:
--   G4 step 2: where launches and LU inputs sit, and the row shift in the consumers' form.
--
--   Definition layer of module `Tile.Construction.Passes.Fup.G4Faces` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fup/G4Faces.lean

import Definitions.hex_1a.hex_f4.Def_Tile_Construction_Passes_Fup_G4Rows
import Init.Core
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Bool
import Init.Data.Cast
import Init.Data.Char.Basic
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Int.Basic
import Init.Data.List.Basic
import Init.Data.List.FinRange
import Init.Data.List.Lemmas
import Init.Data.List.OfFn
import Init.Data.Repr
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.ToString.Basic
import Init.Data.Zero
import Init.GetElem
import Init.Prelude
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
import Mathlib.Data.String.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4Faces

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (Parity)

open Tile.Construction.Passes.Fup.TemplateTables (FLab)

open Tile.Construction.Passes.Fup.TypedFamily (templates0 stationTiles routeTiles tileBitDep faces)

open Tile.Construction.Passes.Fup.G4Codec (enc0 dec0 isLaunch)

open Tile.Construction.Passes.Fup.G4Length (stationTiles_length stationL_length_even stationL_length_odd stationBitDep_length_even stationBitDep_length_odd routeTiles_length)

open Tile.Construction.Passes.Fup.G4Rows (tlab c0 luLab codeG bucketG)

/-- The tiles of the pass-`0` templates of parity `p`, in template order. -/
def tilesP (p : Parity) : List (PhysicalTile 3 FLab) :=
  (stationTiles p false ++ (stationTiles p true).filter tileBitDep) ++ routeTiles p

/-- All template tiles: parity `e`, then `o`. -/
def allT : List (PhysicalTile 3 FLab) := tilesP .even ++ tilesP .odd

/-- `P (k + m) t` for the `m`-th tile `t` of a piece starting at template index `k`. -/
def checkIdx (P : ℕ → PhysicalTile 3 FLab → Bool) : ℕ → List (PhysicalTile 3 FLab) → Bool
  | _, [] => true
  | k, t :: ts => P k t && checkIdx P (k + 1) ts

/-- An LU input label (either parity). -/
def isLU (x : FLab) : Bool := decide (x = luLab .even) || decide (x = luLab .odd)

/-- A launch label only on face `5` of template `432` or `875`. -/
def okL (k i : ℕ) (x : FLab) : Bool := !isLaunch x || (i == 5 && (k == 432 || k == 875))

/-- An LU input on face `4` only at template `0` or `433`. -/
def okU (k i : ℕ) (x : FLab) : Bool := !(i == 4 && isLU x) || (k == 0 || k == 433)

def okFace (k i : ℕ) : Option FLab → Bool
  | none => true
  | some x => okL k i x && okU k i x

/-- The face check of template `k`'s tile `t`. -/
def Q (k : ℕ) (t : PhysicalTile 3 FLab) : Bool :=
  (List.range 6).all fun i => okFace k i ((faces t).getD i none)

/-- The opposite face index (`Tile.Construction.Passes.Fup.Check.oppIdx`). -/
def oppI (i : ℕ) : ℕ := if i % 2 = 0 then i + 1 else i - 1

/-- The receivers of stock row `s` on face `i`: the rows carrying its code on the opposite face. -/
def recvG (s i : ℕ) : List ℕ := if codeG s i = 0 then [] else bucketG (oppI i) (codeG s i)

/-- `Tile.Construction.Passes.Fup.RouteShiftBase.RowShiftDir` on the encoded stock. -/
def RowShiftG (n r i : ℕ) : Prop := recvG (r + n) i = (recvG r i).map (· + n)

end Tile.Construction.Passes.Fup.G4Faces


