-- Prove2me | Definitions.hex_1a.hex_f4.Def_Tile_Construction_Passes_Fup_G4Rows
-- name    : Tile_Construction_Passes_Fup_G4Rows
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T00:00:08.230018+00:00
-- url     : https://prove2.me/theorems/1af45dca-b966-4a0c-9ae5-eadcab65d5de
-- title:
--   Tile.Construction.Passes.Fup.G4Rows
-- statement:
--   G4 step 2: the encoded stock rows, their face codes, buckets and the pass shift.
--
--   Definition layer of module `Tile.Construction.Passes.Fup.G4Rows` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fup/G4Rows.lean

import Definitions.hex_c0.hex_fb.Def_Tile_Construction_Passes_Fup_RowType
import Definitions.hex_de.hex_3a.Def_Tile_Construction_Passes_Fup_G4Codec
import Definitions.hex_1f.hex_c4.Def_Tile_Construction_Passes_Fup_G4Length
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

namespace Tile.Construction.Passes.Fup.G4Rows

open Tile.Construction.Passes.Lift.Lift1J (Parity)

open Tile.Construction.Passes.Fup.TemplateTables (FLab idS)

open Tile.Construction.Passes.Fup.TypedFamily (FupLab templates0 fupRows passLab nextLab fanRowT)

open Tile.Construction.Passes.Fup.G4Codec (enc enc0 dec0 isLaunch parityBit)

open Tile.Construction.Passes.Fup.G4Length (templates0_length)

open Tile.Construction.Passes.Fup.PieceGenerated (TileRow)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

/-- A `flatMap` of lists of length `n` has length `n` times the number of blocks. -/
theorem length_flatMap_const {α β : Type} (n : ℕ) (f : α → List β) (hf : ∀ a, (f a).length = n) :
    ∀ L : List α, (L.flatMap f).length = n * L.length
  | [] => by simp
  | a :: L => by
      rw [List.flatMap_cons, List.length_append, hf, length_flatMap_const n f hf L,
          List.length_cons,
        Nat.left_distrib, Nat.mul_one]
      omega

/-- The port code of a face: `0` blank, `enc x + 1` for label `x`. -/
def portCode : Option FupLab → ℕ
  | none => 0
  | some x => enc x + 1

/-- The typed stock rows: the FUP rows (`876 j + r` is template `r` in pass `j`), then FAN's two
launch tiles (rows `7884`, `7885`). -/
def stockRowsT : List (List (Option FupLab)) := fupRows ++ [fanRowT .even, fanRowT .odd]

theorem stockRowsT_def : stockRowsT = fupRows ++ [fanRowT .even, fanRowT .odd] := by
  rw [stockRowsT]

/-- Face `i` of a typed row (`xm, xp, ym, yp, zm, zp`). -/
def faceAt (row : List (Option FupLab)) (i : ℕ) : Option FupLab := row.getD i none

/-- A typed row as six face codes. -/
def encodeRow (row : List (Option FupLab)) : TileRow :=
  ⟨portCode (faceAt row 0), portCode (faceAt row 1), portCode (faceAt row 2),
    portCode (faceAt row 3), portCode (faceAt row 4), portCode (faceAt row 5)⟩

/-- **The encoded stock**: `tileRows := encode fupRows`, with FAN's two launch rows. -/
def tileRowsG : List TileRow := stockRowsT.map encodeRow

/-- The label of stock row `s` on face `i` (`none` past the end). -/
def labG (s i : ℕ) : Option FupLab := faceAt (stockRowsT.getD s []) i

/-- **The face code of stock row `s` on face `i`.** -/
def codeG (s i : ℕ) : ℕ := portCode (labG s i)

/-- The label of pass-`0` template `r` on face `i`. -/
def tlab (r i : ℕ) : Option FLab := (templates0.getD r []).getD i none

/-- The pass-`0` code of template `r` on face `i` (`0` blank; a launch gets pass `1`'s LU code). -/
def c0 (r i : ℕ) : ℕ := portCode ((tlab r i).map (passLab 0))

/-- Pass `j`'s block of the FUP rows: the templates relabelled by `passLab j`. -/
def passBlock (j : Fin 9) : List (List (Option FupLab)) := templates0.map fun r =>
    r.map (Option.map (passLab j))

/-- `fupRows` as a `flatMap` of the named blocks (by unfolding; nothing is evaluated). -/
theorem fupRows_eq : fupRows = (List.finRange 9).flatMap passBlock := by
  rw [fupRows]
  exact congrArg (fun f => (List.finRange 9).flatMap f) (funext fun j => by rw [passBlock])

theorem passBlock_length (j : Fin 9) : (passBlock j).length = 876 := by
  unfold passBlock
  rw [List.length_map, templates0_length]

theorem fupRows_length : fupRows.length = 7884 := by
  rw [fupRows_eq, length_flatMap_const 876 passBlock passBlock_length (List.finRange 9),
      List.length_finRange]

theorem stockRowsT_length : stockRowsT.length = 7886 := by
  rw [stockRowsT_def, List.length_append, fupRows_length] <;> rfl

theorem tileRowsG_length : tileRowsG.length = 7886 := by
  unfold tileRowsG
  rw [List.length_map, stockRowsT_length]

/-- Pass `j`'s LU input at parity `p` (what pass `j - 1`'s launch hands over). -/
def luLab (p : Parity) : FLab := .inl (.rdr p idS (.lo false 3))

/-- **The bucket of code `u` on face `e`**: the stock rows carrying `u` there, in increasing order
(a definition; never evaluated). -/
def bucketG (e u : ℕ) : List ℕ := (List.range 7886).filter fun s => decide (codeG s e = u)

end Tile.Construction.Passes.Fup.G4Rows


