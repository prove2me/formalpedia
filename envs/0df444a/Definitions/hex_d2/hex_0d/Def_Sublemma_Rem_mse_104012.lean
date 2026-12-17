-- Prove2me | Definitions.hex_d2.hex_0d.Def_Sublemma_Rem_mse_104012
-- name    : Sublemma_Rem_mse_104012
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:55:37.379964+00:00
-- url     : https://prove2.me/theorems/d20d423a-cdd3-52fc-9c12-550e7892815a
-- title:
--   Helpers for mse:104012
-- statement:
--   Lean definitions for A cube-net packing within twelve squares of a 12 by 12 rectangle.
--
--   Source: https://math.stackexchange.com/questions/104012
-- source:
--   https://math.stackexchange.com/questions/104012

import Mathlib

set_option autoImplicit false

namespace Problem

abbrev Cell := ℤ × ℤ
abbrev Axis := ℤ × ℤ × ℤ
abbrev Frame := Axis × Axis × Axis
abbrev Face := Cell × Frame
abbrev Tile := List Face

def negAxis (a : Axis) : Axis := (-a.1,-a.2.1,-a.2.2)

def baseFrame : Frame := ((1,0,0),(0,1,0),(0,0,1))

def turn (u v : Cell) (f : Frame) : Option Frame :=
  let d := (v.1-u.1, v.2-u.2)
  let (a,b,c) := f
  if d = (1,0) then some (negAxis c,b,a)
  else if d = (-1,0) then some (c,b,negAxis a)
  else if d = (0,1) then some (a,negAxis c,b)
  else if d = (0,-1) then some (a,c,negAxis b)
  else none

def connected (seen : List Face) : List Face → Bool
  | [] => true
  | f::fs => (seen.any fun g => (turn g.1 f.1 g.2).isSome) && connected (f::seen) fs

def foldable (tile : Tile) : Prop :=
  tile.length = 6 ∧
  tile.head?.map Prod.snd = some baseFrame ∧
  connected (tile.take 1) (tile.drop 1) = true ∧
  (tile.map fun f => f.2.2.2).Nodup ∧
  (tile.all fun f => tile.all fun g =>
    match turn f.1 g.1 f.2 with
    | none => true
    | some fr => decide (fr = g.2)) = true

def cells (tiles : List Tile) : List Cell := tiles.flatMap (List.map Prod.fst)

end Problem


