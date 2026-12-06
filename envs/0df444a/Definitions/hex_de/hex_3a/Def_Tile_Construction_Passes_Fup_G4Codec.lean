-- Prove2me | Definitions.hex_de.hex_3a.Def_Tile_Construction_Passes_Fup_G4Codec
-- name    : Tile_Construction_Passes_Fup_G4Codec
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T23:54:56.109142+00:00
-- url     : https://prove2.me/theorems/de3aa5b8-61dc-447d-a754-f3b79f0622ac
-- title:
--   Tile.Construction.Passes.Fup.G4Codec
-- statement:
--   G4: the arithmetic codec of the FUP labels.
--
--   Definition layer of module `Tile.Construction.Passes.Fup.G4Codec` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fup/G4Codec.lean

import Definitions.hex_a7.hex_76.Def_Tile_Construction_Passes_Fup_G4CensusStation
import Definitions.hex_7c.hex_14.Def_Tile_Construction_Passes_Fup_TypedFamily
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

namespace Tile.Construction.Passes.Fup.G4Codec

open Tile.Construction.Passes.Lift.Lift1J (Parity LL GLab tag')

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR tagR)

open Tile.Construction.Passes.Fup.TemplateTables (FLab idS stL rtL)

open Tile.Construction.Passes.Fup.TypedFamily (FupLab templates0 passLab bitDep fanRowT)

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort)

open Tile.Construction.Passes.Lift.Lft1Control (step)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Fup.G4CensusStation (northTop northShear returnCount returnBridgeHole returnShearHole readerLabs storeLabs returnLabs loLabs guideLabs forkLabs stationLabs)

def bit : Bool → ℕ
  | true => 1
  | false => 0

/-- Rank of `n` among the naturals without the hole `h`. -/
def rank1 (n h : ℕ) : ℕ := if h < n then n - 1 else n

/-- The `r`-th natural without the hole `h`. -/
def unrank1 (r h : ℕ) : ℕ := if h ≤ r then r + 1 else r

/-- Rank of `n` among the naturals without the holes `h1 < h2`. -/
def rank2 (n h1 h2 : ℕ) : ℕ := rank1 (rank1 n h2) h1

/-- The `r`-th natural without the holes `h1 < h2`. -/
def unrank2 (r h1 h2 : ℕ) : ℕ := unrank1 (unrank1 r h1) h2

def fin2 (n : ℕ) : Fin 2 := ⟨n % 2, Nat.mod_lt _ (by decide)⟩

def baseP : Parity → ℕ
  | .even => 0
  | .odd => 433

def sizeP : Parity → ℕ
  | .even => 433
  | .odd => 443

def lo0 : Parity → ℕ
  | .even => 4
  | .odd => 2

def rdrSize (p : Parity) : ℕ := lo0 p + 15 + 62

def nStore : Parity → ℕ
  | .even => 2
  | .odd => 3

def nTerm : Parity → ℕ
  | .even => 4
  | .odd => 5

/-- Labels of a station's private block before its bridges. -/
def preBridge (p : Parity) (b : Bool) : ℕ := nStore p + northTop b + nTerm p + (returnCount p b - 2)

def prvSize (p : Parity) (b : Bool) : ℕ := preBridge p b + 4 + 16

/-- Offset of station `b`'s private block in the parity block. -/
def prvOff (p : Parity) : Bool → ℕ
  | false => rdrSize p
  | true => rdrSize p + prvSize p false

/-- Offset of the route block in the parity block. -/
def routeOff (p : Parity) : ℕ := rdrSize p + prvSize p false + prvSize p true

/-- Index of `lo _ n` in the reader block: even `n < 4`; odd `n ∈ {0, 3}`. -/
def loIdx : Parity → ℕ → ℕ
  | .even, n => n
  | .odd, n => n / 3

/-- The `lo` index of reader slot `r < lo0 p`. -/
def loOf : Parity → ℕ → ℕ
  | .even, r => r
  | .odd, r => 3 * r

def rdrIdx (p : Parity) : LL → ℕ
  | .lo _ n => loIdx p n
  | .ln e => lo0 p + e.val
  | .bi => lo0 p + 2
  | .cp => lo0 p + 3
  | .branch false => lo0 p + 4
  | .branch true => lo0 p + 5
  | .q false => lo0 p + 6
  | .q true => lo0 p + 7
  | .d false => lo0 p + 8
  | .d true => lo0 p + 9
  | .sa false => lo0 p + 10
  | .sa true => lo0 p + 11
  | .guide .entrance => lo0 p + 12
  | .guide .fork => lo0 p + 13
  | .reset => lo0 p + 14
  | .guide (.edge i) => lo0 p + 15 + i.val
  | _ => 0

def fixOf : ℕ → LL
  | 0 => .ln 0
  | 1 => .ln 1
  | 2 => .bi
  | 3 => .cp
  | 4 => .branch false
  | 5 => .branch true
  | 6 => .q false
  | 7 => .q true
  | 8 => .d false
  | 9 => .d true
  | 10 => .sa false
  | 11 => .sa true
  | 12 => .guide .entrance
  | 13 => .guide .fork
  | _ => .reset

def rdrOf (p : Parity) (r : ℕ) : LL :=
  if r < lo0 p then .lo false (loOf p r)
  else if r - lo0 p < 15 then fixOf (r - lo0 p)
  else .guide (.edge ⟨(r - lo0 p - 15) % 62, Nat.mod_lt _ (by decide)⟩)

def storeIdx : Parity → StoreEdge → ℕ
  | .even, .saSb => 0
  | .even, .sbSc => 1
  | .even, .saSa2 => 0
  | .odd, .saSa2 => 0
  | .odd, .saSb => 1
  | .odd, .sbSc => 2

def storeOf : Parity → ℕ → StoreEdge
  | .even, 0 => .saSb
  | .even, _ => .sbSc
  | .odd, 0 => .saSa2
  | .odd, 1 => .saSb
  | .odd, _ => .sbSc

def prvIdx (p : Parity) (b : Bool) : LL → ℕ
  | .store e => storeIdx p e
  | .northPath n => nStore p + rank1 n (northShear b)
  | .evenJog e => nStore p + northTop b + e.val
  | .evenDrop e => nStore p + northTop b + 2 + e.val
  | .oddRepair n => nStore p + northTop b + n
  | .returnPath n =>
      nStore p + northTop b + nTerm p + rank2 n (returnBridgeHole p b) (returnShearHole p b)
  | .bridge k o => preBridge p b + 2 * k.val + bit o
  | .shear (.northPath _) k => preBridge p b + 4 + k
  | .shear (.returnPath _) k => preBridge p b + 12 + k
  | _ => 0

def termOf : Parity → ℕ → LL
  | .even, r => if r < 2 then .evenJog (fin2 r) else .evenDrop (fin2 (r - 2))
  | .odd, r => .oddRepair r

def prvOf (p : Parity) (b : Bool) (r : ℕ) : LL :=
  if r < nStore p then .store (storeOf p r)
  else if r - nStore p < northTop b then .northPath (unrank1 (r - nStore p) (northShear b))
  else if r - nStore p - northTop b < nTerm p then termOf p (r - nStore p - northTop b)
  else if r < preBridge p b then
    .returnPath (unrank2 (r - nStore p - northTop b - nTerm p) (returnBridgeHole p b)
      (returnShearHole p b))
  else if r - preBridge p b < 4 then
    .bridge (fin2 ((r - preBridge p b) / 2)) (decide ((r - preBridge p b) % 2 = 1))
  else if r - preBridge p b - 4 < 8 then .shear (.northPath (northShear b)) (r - preBridge p b - 4)
  else .shear (.returnPath (returnShearHole p b)) (r - preBridge p b - 12)

def routeIdx : LR → ℕ
  | .tailEdge i => i
  | .westEdge i => 12 + i
  | .lowerEdge true i => 41 + rank2 i 10 35
  | .lowerEdge false i => 85 + rank2 i 10 35
  | .headEdge i => 129 + rank1 i 11
  | .shear (.lowerEdge true 10) k => 178 + k
  | .shear (.lowerEdge true _) k => 186 + k
  | .shear (.lowerEdge false 10) k => 194 + k
  | .shear (.lowerEdge false _) k => 202 + k
  | .shear (.headEdge _) k => 210 + k
  | .lowerStart true => 218
  | .lowerStart false => 219
  | .tailFork => 220
  | .upperStart => 221
  | .westArrive => 222
  | .westIn => 223
  | _ => 0

def routeOf (r : ℕ) : LR :=
  if r < 12 then .tailEdge r
  else if r < 41 then .westEdge (r - 12)
  else if r < 85 then .lowerEdge true (unrank2 (r - 41) 10 35)
  else if r < 129 then .lowerEdge false (unrank2 (r - 85) 10 35)
  else if r < 178 then .headEdge (unrank1 (r - 129) 11)
  else if r < 186 then .shear (.lowerEdge true 10) (r - 178)
  else if r < 194 then .shear (.lowerEdge true 35) (r - 186)
  else if r < 202 then .shear (.lowerEdge false 10) (r - 194)
  else if r < 210 then .shear (.lowerEdge false 35) (r - 202)
  else if r < 218 then .shear (.headEdge 11) (r - 210)
  else if r = 218 then .lowerStart true
  else if r = 219 then .lowerStart false
  else if r = 220 then .tailFork
  else if r = 221 then .upperStart
  else if r = 222 then .westArrive
  else .westIn

/-- **The code of a pass-`0` label.** -/
def enc0 : FLab → ℕ
  | .inl (.rdr p _ l) => baseP p + rdrIdx p l
  | .inl (.prv p _ b l) => baseP p + (prvOff p b + prvIdx p b l)
  | .inr (p, _, l) => baseP p + (routeOff p + routeIdx l)

/-- The label of slot `r` of parity block `p`. -/
def decP (p : Parity) (r : ℕ) : FLab :=
  if r < rdrSize p then .inl (.rdr p idS (rdrOf p r))
  else if r < prvOff p true then .inl (.prv p idS false (prvOf p false (r - prvOff p false)))
  else if r < routeOff p then .inl (.prv p idS true (prvOf p true (r - prvOff p true)))
  else .inr (p, .D, routeOf (r - routeOff p))

/-- **The pass-`0` label of a code.** -/
def dec0 (c : ℕ) : FLab := if c < 433 then decP .even c else decP .odd (c - 433)

/-- The route's launch (it has no code of its own). -/
def isLaunch : FLab → Bool
  | .inr (_, _, .launch) => true
  | _ => false

/-- `x` has a code below `876`, and the code decodes to `x`. -/
abbrev Good (x : FLab) : Prop := enc0 x < 876 ∧ dec0 (enc0 x) = x

def parityBit : Parity → ℕ
  | .even => 0
  | .odd => 1

/-- **The code of a FUP label**: pass `j`'s labels at `876 j`, FAN's launches at `7884 + p`,
FAN's `ln 0`
(G4-b) at `7886 + p`. -/
def enc : FupLab → ℕ
  | .pass j l => 876 * j.val + enc0 l
  | .fan p => 7884 + parityBit p
  | .fanLn p => 7886 + parityBit p

/-- **The FUP label of a code.** -/
def dec (c : ℕ) : FupLab :=
  if h : c < 7884 then .pass ⟨c / 876, by omega⟩ (dec0 (c % 876))
  else if c < 7886 then .fan (if c = 7884 then .even else .odd)
  else .fanLn (if c = 7886 then .even else .odd)

end Tile.Construction.Passes.Fup.G4Codec


