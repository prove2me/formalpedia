-- Prove2me | Definitions.hex_06.hex_0a.Def_Tile_Construction_Passes_Delay_Control
-- name    : Tile_Construction_Passes_Delay_Control
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:09:09.674932+00:00
-- url     : https://prove2.me/theorems/060a563f-dbf2-4c5c-9eee-0c22094fd3b0
-- title:
--   Tile.Construction.Passes.Delay.Control
-- statement:
--   Source DELAY control from `design-round3/TRAVEL/dly.py:29-101`.
--
--   Definition layer of module `Tile.Construction.Passes.Delay.Control` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/Control.lean

import Mathlib.Tactic

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Control

inductive Mode where
  | D | T
  deriving DecidableEq, Repr

/-- Finite enumeration of the two source modes. -/
instance : Fintype Mode :=
  Fintype.ofEquiv Bool
    { toFun := fun
        | false => .D
        | true => .T
      invFun := fun
        | .D => false
        | .T => true
      left_inv := by intro b; cases b <;> rfl
      right_inv := by intro m; cases m <;> rfl }

inductive Parity where
  | even | odd
  deriving DecidableEq, Repr

/-- Finite enumeration of pass parities by their Boolean encoding. -/
instance : Fintype Parity :=
  Fintype.ofEquiv Bool
    { toFun := fun
        | false => .even
        | true => .odd
      invFun := fun
        | .even => false
        | .odd => true
      left_inv := by intro b; cases b <;> rfl
      right_inv := by intro p; cases p <;> rfl }

def Parity.flip : Parity → Parity
  | .even => .odd
  | .odd => .even

/-- `p_m = ceil(32m/17)` for `m = 0,...,16`. -/
def outputPhase (phase : Fin 32) : Bool :=
  (List.range 17).any fun m => phase.val == (32 * m + 16) / 17

inductive StateView where
  | idle (phase : Fin 32)
  | output (phase : Fin 32) (first held seen : Bool)
  deriving DecidableEq, Fintype

def valid : StateView → Bool
  | .idle phase => !outputPhase phase
  | .output phase first _ _ =>
      outputPhase phase && (!first || phase.val == 0)

abbrev DState := {v : StateView // valid v = true}

inductive DKey where
  | idle (phase : Nat)
  | deposit (phase : Nat) (bit first final : Bool)
  | dormant
  deriving DecidableEq, Repr

/-- Encode source parity as the pass-parity bit (`false` is even). -/
def Parity.toBool : Parity → Bool
  | .even => false
  | .odd => true

/-- Decode a pass-parity bit into the source alphabet. -/
def Parity.ofBool (b : Bool) : Parity := if b then .odd else .even

/-- UNIFORM recovers the first DELAY pass parity from the current parity and
final phase. The phase is `(D - 1) % 32`, whose parity is `(D - 1) % 2`. -/
def uniformLaunch (p : Parity) (phase : Nat) : Parity :=
  if phase % 2 = 0 then p else p.flip

def DKey.live : DKey → Bool
  | .dormant => false
  | _ => true

/-- Source transducer: output phases write the held bit, then hold the read
bit and remember if a one has passed; idle phases copy. -/
def delta (s : DState) (read : Bool) : Bool × DState :=
  match s with
  | ⟨.idle _, _⟩ => (read, s)
  | ⟨.output phase first held seen, h⟩ =>
      (held, ⟨.output phase first read (seen || held), h⟩)

/-- The source suppresses a deposit when the header is invalid or when the
first output pass would end a one-symbol word. Dormant reset spellings retain
full state identity in `ResetToken`, outside this keyed route result. -/
def keyOf (s : DState) : DKey :=
  match s.val with
  | .idle phase => .idle phase.val
  | .output phase first held seen =>
      if !seen && (!held || first) then .dormant
      else .deposit phase.val held first (!seen)

/-- The next pass starts at the next phase, with zero held and seen bits. -/
def startOf (phase : Nat) (first : Bool) : DState := by
  let ph : Fin 32 := ⟨phase % 32, Nat.mod_lt _ (by omega)⟩
  by_cases ho : outputPhase ph = true
  · refine ⟨.output ph (first && ph.val == 0) false false, ?_⟩
    simp [valid, ho]
    cases first <;> by_cases hz : ph = 0 <;> simp [hz]
  · refine ⟨.idle ph, ?_⟩
    simp [valid, ho]

def initial : DState := startOf 0 true

def bitName (b : Bool) : String := if b then "1" else "0"

def stateName (s : DState) : String :=
  match s.val with
  | .idle phase => "DLY.I" ++ toString phase.val
  | .output phase first held seen =>
      "DLY.O" ++ toString phase.val ++ (if first then "F" else "") ++
        "p" ++ bitName held ++ "s" ++ bitName seen

def sourceStateName (p : Parity) (s : DState) : String :=
  (if p == .even then "e" else "o") ++ ":k" ++ stateName s

def mkOutput (phase : Fin 32) (h : outputPhase phase = true)
    (first held seen : Bool) : DState := by
  refine ⟨.output phase (first && phase.val == 0) held seen, ?_⟩
  simp [valid, h]
  cases first <;> by_cases hz : phase = 0 <;> simp [hz]

end Tile.Construction.Passes.Delay.Control


