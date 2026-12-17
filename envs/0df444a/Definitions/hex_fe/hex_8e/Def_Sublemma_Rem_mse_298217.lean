-- Prove2me | Definitions.hex_fe.hex_8e.Def_Sublemma_Rem_mse_298217
-- name    : Sublemma_Rem_mse_298217
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:55:53.182876+00:00
-- url     : https://prove2.me/theorems/fe8edd8c-4ba5-5be6-b05d-a9b1822ec0c1
-- title:
--   Helpers for mse:298217
-- statement:
--   Lean definitions for Finite snapshots of the two-state turmite.
--
--   Source: https://math.stackexchange.com/questions/298217
-- source:
--   https://math.stackexchange.com/questions/298217

import Mathlib

set_option autoImplicit false

namespace Problem

abbrev Cell := ℤ × ℤ

structure Board where
  position : Cell
  direction : Fin 4
  state : Bool
  painted : List Cell

def move (d : Fin 4) : Cell :=
  match d.val with
  | 0 => (0,1)
  | 1 => (1,0)
  | 2 => (0,-1)
  | _ => (-1,0)

def rule : Bool → Bool → Bool × Fin 4 × Bool
  | false, false => (false,0,true)
  | false, true => (false,2,false)
  | true, false => (true,2,false)
  | true, true => (true,1,true)

def step (x : Board) : Board :=
  let (ink,turn,s) := rule x.state (x.painted.contains x.position)
  let d := x.direction+turn
  let m := move d
  let cells := if ink then
    if x.painted.contains x.position then x.painted else x.position::x.painted
    else x.painted.erase x.position
  ⟨(x.position.1+m.1,x.position.2+m.2),d,s,cells⟩

def run : ℕ → Board
  | 0 => ⟨(0,0),0,false,[]⟩
  | n+1 => step (run n)

def snapshot (n : ℕ) : Cell × Fin 4 × Bool × ℕ :=
  let b := run n
  (b.position,b.direction,b.state,b.painted.length)

end Problem


