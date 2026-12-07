-- Prove2me | Definitions.hex_f0.hex_28.Def_PvsNP_BlindSweepTimingMatrix
-- name    : PvsNP_BlindSweepTimingMatrix
-- status  : Definition
-- author  : @Jie Luo
-- created : 2026-12-06T09:00:23.093526+00:00
-- url     : https://prove2.me/theorems/f028b155-f9f9-545b-8411-b12c7f3147c7
-- title:
--   Finite max-plus timing for read-only forward intervals
-- statement:
--   A cell traversal reads a fixed letter and returns an outgoing port and duration, or reports failure. A filling chooses one allowed letter in each cell. An interval matrix stores the largest duration for each reachable port pair. The failure port is absorbing, so a missing or unsupported cell transfer cannot disappear during concatenation. Binary powering composes repeated intervals.
-- source:
--   Read-only single-direction interval certificate considered for recorded timing coverage, https://prove2.me/theorems/c3c13f23-ea79-592a-a993-b2f939db137a .

import Mathlib

set_option autoImplicit false

namespace PvsNP.BlindSweepTimingMatrix

inductive Tick (Q : Type) where
  | stay (next : Q)
  | exit (port : Q)

inductive Leaves {Q A : Type} (row : Q → A → Tick Q) (letter : A) :
    Q → Q → ℕ → Prop
  | exit {start port : Q} (one : row start letter = .exit port) :
      Leaves row letter start port 1
  | stay {start middle port : Q} {ticks : ℕ}
      (one : row start letter = .stay middle)
      (tail : Leaves row letter middle port ticks) :
      Leaves row letter start port (ticks+1)

def leaveWithin {Q A : Type} (row : Q → A → Tick Q) (letter : A) :
    ℕ → Q → Option (Q × ℕ)
  | 0, _ => none
  | fuel+1, start =>
    match row start letter with
    | .exit port => some (port,1)
    | .stay middle => (leaveWithin row letter fuel middle).map fun (port,ticks) => (port,ticks+1)

def run {Q A : Type} (cell : Q → A → Option (Q × ℕ)) : List A → Q → Option (Q × ℕ)
  | [], start => some (start, 0)
  | letter::rest, start => do
    let (middle,t₁) ← cell start letter
    let (finish,t₂) ← run cell rest middle
    some (finish,t₁+t₂)

inductive Fits {A : Type} : List (List A) → List A → Prop
  | nil : Fits [] []
  | cons {options : List A} {letter : A} {rest : List (List A)} {letters : List A}
      (allowed : letter ∈ options) (tail : Fits rest letters) :
      Fits (options :: rest) (letter :: letters)

inductive Path {Q A : Type} (cell : Q → A → Option (Q × ℕ)) :
    List (List A) → Q → Q → ℕ → Prop
  | nil (start : Q) : Path cell [] start start 0
  | cons {options : List A} {rest : List (List A)} {letter : A} {start middle finish : Q}
      {t₁ t₂ : ℕ} (allowed : letter ∈ options) (one : cell start letter = some (middle,t₁))
      (tail : Path cell rest middle finish t₂) :
      Path cell (options :: rest) start finish (t₁+t₂)

def Maximizes (costs : ℕ → Prop) : Option ℕ → Prop
  | none => ∀ t, ¬ costs t
  | some maximum => costs maximum ∧ ∀ t, costs t → t ≤ maximum

def chooseMax : Option ℕ → Option ℕ → Option ℕ
  | none, y => y
  | x, none => x
  | some x, some y => some (max x y)

def addCosts : Option ℕ → Option ℕ → Option ℕ
  | some x, some y => some (x+y)
  | _, _ => none

def largest {I : Type} (f : I → Option ℕ) (choices : List I) : Option ℕ :=
  choices.foldr (fun i tail => chooseMax (f i) tail) none

abbrev Matrix (Q : Type) := Q → Q → Option ℕ

def Represents {Q A : Type} (cell : Q → A → Option (Q × ℕ))
    (shape : List (List A)) (matrix : Matrix Q) : Prop :=
  ∀ start finish, Maximizes (Path cell shape start finish) (matrix start finish)

def identity {Q : Type} [DecidableEq Q] : Matrix Q :=
  fun start finish => if start = finish then some 0 else none

def atom {Q A : Type} [DecidableEq Q] (cell : Q → A → Option (Q × ℕ)) (letters : List A) :
    Matrix Q := fun start finish =>
  largest (fun letter =>
    match cell start letter with
    | none => none
    | some (port,ticks) => if port = finish then some ticks else none) letters

def join {Q : Type} (ports : List Q) (left right : Matrix Q) : Matrix Q :=
  fun start finish => largest (fun middle => addCosts (left start middle) (right middle finish)) ports

def power {Q : Type} [DecidableEq Q] (ports : List Q) (matrix : Matrix Q) (count : ℕ) :
    Matrix Q :=
  if count = 0 then identity else
    let half := power ports matrix (count/2)
    let twice := join ports half half
    if count%2 = 0 then twice else join ports twice matrix
termination_by count
decreasing_by omega

def totalize {Q A : Type} (cell : Q → A → Option (Q × ℕ)) :
    Q ⊕ Unit → A → Option ((Q ⊕ Unit) × ℕ)
  | .inr (), _ => some (.inr (),0)
  | .inl state, letter =>
    match cell state letter with
    | none => some (.inr (),0)
    | some (out,ticks) => some (.inl out,ticks)

end PvsNP.BlindSweepTimingMatrix


