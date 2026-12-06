-- Prove2me | Definitions.hex_62.hex_c8.Def_Tile_Construction_Passes_Fup_G4Contact
-- name    : Tile_Construction_Passes_Fup_G4Contact
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T00:18:44.321589+00:00
-- url     : https://prove2.me/theorems/62c89151-edfc-47eb-967b-f337848b8c96
-- title:
--   Tile.Construction.Passes.Fup.G4Contact
-- statement:
--   G4 step 2: the FUP contact checker on the encoded stock (ContactGen restated).
--
--   Definition layer of module `Tile.Construction.Passes.Fup.G4Contact` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fup/G4Contact.lean

import Definitions.hex_33.hex_a0.Def_Tile_Construction_Passes_Cbp_RawCbp_grp
import Definitions.hex_0b.hex_27.Def_Tile_Construction_Passes_Fup_G4Faces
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

namespace Tile.Construction.Passes.Fup.G4Contact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (written)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Lift.Lift1J (Parity LL tag dirG Ent ents annotate parentC relabel inLab stationL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR tagR dirR EntR annotateR eT eLo eW eH allE luE inLabR TR LoR WR HR)

open Tile.Construction.Passes.Fup.TemplateTables (FLab idS stL rtL dirFL)

open Tile.Construction.Passes.Fup.TypedFamily (FupLab templates0 stationTiles routeTiles tileBitDep faces passLab nextLab)

open Tile.Construction.Passes.Fup.G4Codec (enc enc0 dec dec0 isLaunch)

open Tile.Construction.Passes.Fup.G4Rows (tileRowsG tileRowsG_length codeG tlab luLab portCode)

open Tile.Construction.Passes.Fup.G4Faces (tilesP allT)

/-- A label on the receiving face is received from there; on any other face it points against its
receiving direction (`Tile.Construction.Passes.Fup.TemplateTables.FaceLaw`). -/
def FaceLaw (t : PhysicalTile 3 FLab) (ind : Direction 3) : Prop :=
  ∀ e γ, t e = some γ → (e = ind → dirFL γ = e) ∧ (e ≠ ind → dirFL γ = e.opposite)

/-- The mask of a pass-`0` label: its producing face (against its receiving direction). -/
def maskL (x : FLab) : ℕ := 2 ^ Tile.Construction.Passes.Fup.Check.idx (dirFL x).opposite

/-- The mask of a FUP label. -/
def maskG : FupLab → ℕ
  | .pass _ x => maskL x
  | .fan _ => 32
  | .fanLn _ => 2

/-- **The mask of label number `c`** (`Tile.Construction.Passes.Fup.Check.maskOf` on the
generator). -/
def maskOfG (c : ℕ) : ℕ := if c < 7888 then maskG (dec c) else 0

/-- Face `d` of `t` carries a label received from `d`. -/
def recvAt (t : PhysicalTile 3 FLab) (d : Direction 3) : Bool :=
  match t d with
  | some γ => decide (dirFL γ = d)
  | none => false

/-- The input face index of a template tile. -/
def predT (t : PhysicalTile 3 FLab) : ℕ :=
  if recvAt t xm then 0 else if recvAt t xp then 1 else if recvAt t ym then
                                                          2 else if recvAt t yp then 3
  else if recvAt t zm then 4 else 5

/-- **The input face index of stock row `k`** (that of its template). -/
def predG (k : ℕ) : ℕ := ((allT[k % 876]?).map predT).getD 0

/-- Base-`8` digits, lowest first. -/
def digitsNat : List ℕ → ℕ
  | [] => 0
  | d :: ds => d + 8 * digitsNat ds

/-- **`Tile.Construction.Passes.Fup.Check.predNat` on the generator.** -/
def predNatG : ℕ := digitsNat ((List.range 7884).map predG)

/-- `Tile.Construction.Passes.Fup.Check.faceOK` with the generated masks. -/
def faceOKG (r : Tile.Construction.Passes.Fup.PieceGenerated.TileRow) (p : ℕ) (d : Direction 3) :
    Bool :=
  Tile.Construction.Passes.Fup.Check.code r d == 0 || Tile.Construction.Passes.Fup.Check.idx d ==
      p ||
    Tile.Construction.Passes.Fup.Check.bit (maskOfG (Tile.Construction.Passes.Fup.Check.code r d -
        1)) (Tile.Construction.Passes.Fup.Check.idx d)

def rowOKG (r : Tile.Construction.Passes.Fup.PieceGenerated.TileRow) (p : ℕ) : Bool :=
    decide (p < 6) && Tile.Construction.Passes.Fup.Check.dirs.all (faceOKG r p)

def rowsOKG : ℕ → List Tile.Construction.Passes.Fup.PieceGenerated.TileRow → ℕ → Bool
  | 0, _, _ => true
  | m + 1, r :: rs, n => rowOKG r (n % 8) && rowsOKG m rs (n / 8)
  | _ + 1, [], _ => false

/-- **`Tile.Construction.Passes.Fup.Check.fupCheck` on the generator.** -/
def fupCheckG : Bool :=
  rowsOKG 7884 tileRowsG predNatG && (List.range 7888).all fun c =>
      Tile.Construction.Passes.Fup.Check.pairFree (maskOfG c)

end Tile.Construction.Passes.Fup.G4Contact


