-- Prove2me | Definitions.hex_f6.hex_e8.Def_Prove2MeSpiveyWar
-- name    : Prove2MeSpiveyWar
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T03:30:40.529829+00:00
-- url     : https://prove2.me/theorems/f6e8f1db-8def-5cb5-94fe-5c68a29fdf58
-- title:
--   Standard three-player War has cycles under each winner-first convention — definitions
-- statement:
--   Each state lists the three queues front to back. Each round removes its three front cards and appends the ordered trick to the winner. A standard state has every rank exactly once and the sizes from round-robin dealing. A cycle returns for the first time at the stated turn and all players have a card at all times.
-- source:
--   Michael Z. Spivey, Cycles in War, Question 5, pp. 762–763, https://math.colgate.edu/~integers/kg2/kg2.pdf#page=17

import Mathlib

namespace Prove2MeSpiveyWar

structure State where
  a : List Nat
  b : List Nat
  c : List Nat
  deriving DecidableEq, Repr

inductive Policy where
  | rank | seat | clockwise
  deriving DecidableEq, Repr

def live (s : State) : Bool :=
  !s.a.isEmpty && !s.b.isEmpty && !s.c.isEmpty

def collect (p : Policy) (winner x y z : Nat) : List Nat :=
  match p with
  | .rank => if x > y then
      (if y > z then [x,y,z] else if x > z then [x,z,y] else [z,x,y])
    else (if x > z then [y,x,z] else if y > z then [y,z,x] else [z,y,x])
  | .seat => if winner = 0 then [x,y,z]
      else if winner = 1 then [y,x,z] else [z,x,y]
  | .clockwise => if winner = 0 then [x,y,z]
      else if winner = 1 then [y,z,x] else [z,x,y]

def step (p : Policy) (s : State) : State :=
  match s.a, s.b, s.c with
  | x::xs, y::ys, z::zs =>
    let winner := if x > y && x > z then 0 else if y > z then 1 else 2
    let trick := collect p winner x y z
    if winner = 0 then ⟨xs ++ trick, ys, zs⟩
    else if winner = 1 then ⟨xs, ys ++ trick, zs⟩
    else ⟨xs, ys, zs ++ trick⟩
  | _, _, _ => s

def run (p : Policy) : Nat → State → State
  | 0, s => s
  | n+1, s => run p n (step p s)

def rankDeal: State := ⟨
  [15,7,16,8,1,22,17,9],
  [10,2,23,18,11,19,12,3],
  [4,20,13,5,21,14,6]⟩

def seatDeal : State := ⟨
  [1,2,14,3,4,15,5,6],
  [16,17,7,8,21,9,18],
  [10,22,11,19,20,12,13]⟩

def clockwiseDeal : State := ⟨
  [35,1,2,36,24,3,25,4,5,43,37,6,38,7,8],
  [26,9,10,44,11,39,40,27,12,41,13,28,29,14,15],
  [16,30,31,17,18,32,19,20,33,21,22,42,23,34]⟩

/-- Every rank 1,...,N occurs exactly once and the sizes are those of a
round-robin deal starting with player A. -/
def standard (s : State) : Prop :=
  let cards := s.a ++ s.b ++ s.c
  (List.range' 1 cards.length).all (fun c => cards.count c == 1) = true ∧
  s.a.length = (cards.length + 2) / 3 ∧
  s.b.length = (cards.length + 1) / 3 ∧
  s.c.length = cards.length / 3

def LiveCycle (p : Policy) (s : State) (period : ℕ) : Prop :=
  standard s ∧ run p period s=s ∧
    (∀ t, 0<t → t<period → run p t s≠s) ∧
    ∀ t, live (run p t s)=true

end Prove2MeSpiveyWar


