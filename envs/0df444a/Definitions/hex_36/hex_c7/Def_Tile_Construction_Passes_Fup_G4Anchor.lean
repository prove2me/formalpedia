-- Prove2me | Definitions.hex_36.hex_c7.Def_Tile_Construction_Passes_Fup_G4Anchor
-- name    : Tile_Construction_Passes_Fup_G4Anchor
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T00:09:23.626444+00:00
-- url     : https://prove2.me/theorems/36c78965-4363-4572-b5f5-02fcb35d1816
-- title:
--   Tile.Construction.Passes.Fup.G4Anchor
-- statement:
--   G4 step 2: distinct row anchors on the encoded stock (AnchorGen restated).
--
--   Definition layer of module `Tile.Construction.Passes.Fup.G4Anchor` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fup/G4Anchor.lean

import Definitions.hex_1a.hex_f4.Def_Tile_Construction_Passes_Fup_G4Rows
import Definitions.hex_3d.hex_c1.Def_Tile_Construction_Passes_Fup_RestrictCodeCore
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

namespace Tile.Construction.Passes.Fup.G4Anchor

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (Parity)

open Tile.Construction.Passes.Fup.TemplateTables (FLab)

open Tile.Construction.Passes.Fup.TypedFamily (stationTiles routeTiles tileBitDep faces passLab)

open Tile.Construction.Passes.Fup.IdentityTiles (idStationTiles idRouteTiles stationTiles_eq)

open Tile.Construction.Passes.Fup.G4Rows (tlab c0 codeG labG faceAt portCode tileRowsG tileRowsG_length)

open Tile.Construction.Passes.Fup.PieceGenerated (TileRow)

open Tile.Construction.Passes.Fup.RestrictCodeCore (anchorCode)

/-- The anchor face of six codes: the first nonblank in `ym, yp, zm, zp, xm, xp` (indices `2, 3, 4,
5, 0, 1`). -/
def afdC (c : ℕ → ℕ) : ℕ :=
  if c 2 ≠ 0 then 2 else if c 3 ≠ 0 then 3 else if c 4 ≠ 0 then 4 else if c 5 ≠ 0 then 5
  else if c 0 ≠ 0 then 0 else 1

/-- The rank of a face in the anchor order. -/
def rk (i : ℕ) : ℕ :=
  if i = 2 then
      0 else if i = 3 then 1 else if i = 4 then 2 else if i = 5 then 3 else if i = 0 then 4 else 5

/-- The anchor of stock row `s`. -/
def anchorG (s : ℕ) : ℕ := anchorCode ⟨codeG s 0, codeG s 1, codeG s 2, codeG s 3, codeG s 4,
    codeG s 5⟩

/-- The pass-`0` code of a template tile on face `i`. -/
def codeT (t : PhysicalTile 3 FLab) (i : ℕ) : ℕ :=
    portCode (((faces t).getD i none).map (passLab 0))

/-- The anchor key of a template tile. -/
def keyT (t : PhysicalTile 3 FLab) : ℕ := 7889 * rk (afdC (codeT t)) + codeT t (afdC (codeT t))

def loA : Parity → ℕ
  | .even => 1
  | .odd => 434

def hiA : Parity → ℕ
  | .even => 433
  | .odd => 876

/-- The anchor code of a tile of parity `p` lies in `p`'s code range (nonblank, not a launch). -/
def anchorOK (p : Parity) (t : PhysicalTile 3 FLab) : Bool :=
  decide (loA p ≤ codeT t (afdC (codeT t)) ∧ codeT t (afdC (codeT t)) ≤ hiA p)

/-- Two pieces of parity `p`: anchor codes in range, keys without repetition. -/
def pairOK (p : Parity) (A B : List (PhysicalTile 3 FLab)) : Bool :=
  (A ++ B).all (anchorOK p) && decide (((A ++ B).map keyT).Nodup)

/-- The anchor key of template `r`. -/
def key0 (r : ℕ) : ℕ := 7889 * rk (afdC (c0 r)) + c0 r (afdC (c0 r))

end Tile.Construction.Passes.Fup.G4Anchor


