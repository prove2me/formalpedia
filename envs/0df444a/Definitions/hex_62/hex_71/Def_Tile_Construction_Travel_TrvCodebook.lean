-- Prove2me | Definitions.hex_62.hex_71.Def_Tile_Construction_Travel_TrvCodebook
-- name    : Tile_Construction_Travel_TrvCodebook
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:38:44.76866+00:00
-- url     : https://prove2.me/theorems/62713c35-e409-4c2c-ac98-a52d6a83c40b
-- title:
--   Tile.Construction.Travel.TrvCodebook
-- statement:
--   The fixed paper TRAVEL map and its direct source-symbol correspondence.
--
--   Definition layer of module `Tile.Construction.Travel.TrvCodebook` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Travel/TrvCodebook.lean

import Definitions.hex_c3.hex_4f.Def_Tile_Construction_Travel_RouteOK
import Mathlib.Data.Nat.Size
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvCodebook

open Tile.Construction.Travel.RouteOK

open Tile.Construction.Travel.TrvKey

open Tile.Construction.Travel.TrvControl (State written step finalKey initial)

/-- Final rows use the paper's explicit key order, which differs from the
source Key constructor order at next/delay. -/
def finalRow : Key → State
  | .contD => 0 | .contT => 1
  | .delayD => 2 | .delayT => 3
  | .nextD => 4 | .nextT => 5
  | .tdmD => 6 | .tdmT => 7
  | .tdn0 => 8 | .tdn1 => 9 | .tdn3 => 10

def postRow : Key → State
  | .contD => 451 | .contT => 445
  | .delayD => 284 | .delayT => 167
  | .nextD => 303 | .nextT => 285
  | .tdmD => 222 | .tdmT => 209
  | .tdn0 => 29 | .tdn1 => 72 | .tdn3 => 544

/-- These are exactly the two printed sixteen-entry source prefix maps.
The default only makes the map total outside the proved reachable bound. -/
def preRow (mode : Mode) (count : Nat) : State :=
  match mode with
  | .D => ([469,470,472,495,79,577,390,590,497,135,50,375,471,336,180,441] :
      List State).getD count 11
  | .T => ([33,66,524,121,561,130,249,213,233,120,515,17,182,512,509,441] :
      List State).getD count 11

def decRow : Bool → Bool → Bool → State
  | false,false,false => 183 | false,false,true => 105
  | false,true,false => 454 | false,true,true => 498
  | true,false,false => 63 | true,false,true => 56
  | true,true,false => 461 | true,true,true => 625

def termRow (program : Option PK) (position : Bool) : State :=
  match program with
  | some .n => if position then 271 else 352
  | some .tdn0 => if position then 212 else 54
  | some .dly => if position then 320 else 97
  | some .tdm => if position then 310 else 188
  | some .tdn1 => if position then 587 else 388
  | some .tdn3 => if position then 371 else 624
  | none => if position then 611 else 156

def scanRow : PK → Bool → Bool → State
  | .n,false,false => 527 | .n,false,true => 568
  | .n,true,false => 621 | .n,true,true => 413
  | .dly,false,false => 214 | .dly,false,true => 159
  | .dly,true,false => 368 | .dly,true,true => 118
  | .tdm,false,false => 57 | .tdm,false,true => 189
  | .tdm,true,false => 348 | .tdm,true,true => 316
  | _,_,_ => 11

/-- The paper map on Reach, with an arbitrary total extension elsewhere.
Decrement ignores its counter index because its source rule never consults
it; termination retains exactly prog(index). No injectivity or
intermediate-bit-state interpretation is claimed. -/
def phi : Q → State
  | .d .D false => 416 | .d .D true => 528
  | .d .T false => 513 | .d .T true => 593
  | .pre mode count => preRow mode count
  | .dec _ borrow position nonzero => decRow borrow position nonzero
  | .term index position => termRow (prog index) position
  | .scan program position nonzero => scanRow program position nonzero
  | .post key => postRow key
  | .fin key => finalRow key
  | .bad => 11

/-- The exact source reachability domain of the printed map. This is
proved from Reach; it neither replaces nor restricts the codebook's Reach. -/
def Domain : Q → Prop
  | .d .. => True
  | .pre _ count => count ≤ 15
  | .dec index .. | .term index _ => 1 ≤ index ∧ index ≤ 15
  | .scan program .. => program = .n ∨ program = .dly ∨ program = .tdm
  | .post .. | .fin .. => True
  | .bad => False

end Tile.Construction.Travel.TrvCodebook


