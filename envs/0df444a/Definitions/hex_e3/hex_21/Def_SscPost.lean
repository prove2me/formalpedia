-- Prove2me | Definitions.hex_e3.hex_21.Def_SscPost
-- name    : SscPost
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:35.674135+00:00
-- url     : https://prove2.me/theorems/e321f8f9-1762-5286-bfa7-f632e150128d
-- title:
--   Finite-state sequential composition on one tape
-- statement:
--   The state table runs two arbitrary finite-control machines on the same tape with one transition for the handoff. Specializing the second table to the binary nonzero decoder gives the CSP output machine.

import Definitions.hex_e6.hex_0f.Def_SscTapes

namespace Ssc

def firstLabel {q : ℕ} (r : ℕ) (i : Fin (q+1)) : Fin ((q+(r+1))+1) :=
  ⟨i.val, by have := i.isLt; omega⟩

def secondLabel (q : ℕ) {r : ℕ} (i : Fin (r+1)) : Fin ((q+(r+1))+1) :=
  ⟨q+1+i.val, by have := i.isLt; omega⟩

/-- Each transition of either component is copied to its own block of finite states.
One additional transition hands the unchanged head symbol and tape to the second machine. -/
def sequenceTM {q r : ℕ} (M : Machine q) (N : Machine r) : Machine (q+(r+1)) := fun state symbol =>
  if h : state.val < q+1 then
    match M ⟨state.val,h⟩ symbol with
    | some (i, action) => some (firstLabel r i, action)
    | none => some (secondLabel q 0, .write symbol)
  else
    let i : Fin (r+1) := ⟨state.val-(q+1), by have := state.isLt; omega⟩
    (N i symbol).map (fun instruction => (secondLabel q instruction.1, instruction.2))

@[simp] theorem sequence_first {q r : ℕ} (M : Machine q) (N : Machine r) (i : Fin (q+1)) (x : Symbol) :
    sequenceTM M N (firstLabel r i) x =
      match M i x with
      | some (j,a) => some (firstLabel r j,a)
      | none => some (secondLabel q 0,.write x) := by
  simp [sequenceTM, firstLabel, i.isLt]

@[simp] theorem sequence_second {q r : ℕ} (M : Machine q) (N : Machine r) (i : Fin (r+1)) (x : Symbol) :
    sequenceTM M N (secondLabel q i) x =
      (N i x).map (fun action => (secondLabel q action.1, action.2)) := by
  have h : ¬ q+1+i.val < q+1 := by omega
  simp [sequenceTM, secondLabel, h]

def originalLabel {q : ℕ} (i : Fin (q+1)) : Fin ((q+6)+1) := firstLabel 5 i
def decoderLabel (q : ℕ) (i : Fin 6) : Fin ((q+6)+1) := secondLabel q i

def withZeroTest {q : ℕ} (M : Machine q) : Machine (q+6) := sequenceTM M zeroTest

def liftPos {q r : ℕ} (f : Fin (q+1) → Fin (r+1)) (z : Cfg q × ℤ) : Cfg r × ℤ :=
  (⟨f z.1.q, z.1.Tape⟩, z.2)

@[simp] theorem original_transition {q : ℕ} (M : Machine q) (i : Fin (q+1)) (x : Symbol) :
    withZeroTest M (originalLabel i) x =
      match M i x with
      | some (j,a) => some (originalLabel j,a)
      | none => some (decoderLabel q 0,.write x) := sequence_first M zeroTest i x

@[simp] theorem decoder_transition {q : ℕ} (M : Machine q) (i : Fin 6) (x : Symbol) :
    withZeroTest M (decoderLabel q i) x =
      (zeroTest i x).map (fun action => (decoderLabel q action.1, action.2)) := sequence_second M zeroTest i x

end Ssc


