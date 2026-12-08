-- Prove2me | Definitions.hex_e4.hex_52.Def_Prove2MeStrongWriteOnceMemory
-- name    : Prove2MeStrongWriteOnceMemory
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:16:37.240563+00:00
-- url     : https://prove2.me/theorems/e4525eb0-aecd-54fe-b548-5aff16083d5c
-- title:
--   Uniform deterministic capacity-achieving constant-weight strong WOM codes — definitions
-- statement:
--   A state and a written subset are exact binary masks. The decoder receives the public code parameters and the written mask, with no initial state. Uniform finite-state Post-Turing machines compute the block message length and the two maps in time polynomial in their input length, using a unary public size header. This is polynomial in the block length for the inputs in the theorem.
-- source:
--   En Gad–Yaakobi–Jiang–Bruck, Definition 12 and Proposition 13, p. 4216, https://yaakobi.net.technion.ac.il/files/2015/11/16_RM_Rewriting_IT15.pdf

import Mathlib

namespace Prove2MeStrongWriteOnceMemory

open Turing

abbrev Alphabet (extra : ℕ) := Option (Bool ⊕ Fin extra)

structure Machine where
  extra : ℕ
  states : ℕ
  δ : TM0.Machine (Alphabet extra) (Fin (states+1))
  accept : Fin (states+1) → Bool

abbrev Configuration (M : Machine) :=
  TM0.Cfg (Alphabet M.extra) (Fin (M.states+1)) × ℤ

def symbol (extra : ℕ) (b : Bool) : Alphabet extra := some (.inl b)

def headAfter {extra : ℕ} (a : TM0.Stmt (Alphabet extra)) (head : ℤ) : ℤ :=
  match a with
  | .move .left => head-1
  | .move .right => head+1
  | .write _ => head

def next (M : Machine) (s : Option (Configuration M)) : Option (Configuration M) := do
  let (c,head) ← s
  let (_,a) ← M.δ c.q c.Tape.head
  let c' ← TM0.step M.δ c
  return (c',headAfter a head)

def run (M : Machine) (w : List Bool) (t : ℕ) : Option (Configuration M) :=
  ((next M)^[t]) (some (TM0.init (w.map (symbol M.extra)),0))

def Halted (M : Machine) (w : List Bool) (t : ℕ) (c : Configuration M) : Prop :=
  run M w t=some c ∧ M.δ c.1.q c.1.Tape.head=none

def Output (M : Machine) (c : Configuration M) (w : List Bool) : Prop :=
  ∀ i : ℕ, c.1.Tape.right₀.nth i=(w[i]?).map (symbol M.extra)

def polynomial (C d n : ℕ) : ℕ := C*(n+1)^d


def unary (n : ℕ) : List Bool := List.replicate n true++[false]

def Timed (M : Machine) (C d : ℕ) (input output : List Bool) : Prop :=
  ∃ t : ℕ, t ≤ polynomial C d input.length ∧ ∃ c, Halted M input t c ∧ Output M c output

def header (n S W : ℕ) : List Bool := unary n++unary S++unary W
def weight (w : List Bool) : ℕ := w.count true

def Submask (written available : List Bool) : Prop :=
  ∀ i : ℕ, written[i]?=some true → available[i]?=some true

def UniformCode (K : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∃ construct encoder decoder : Machine, ∃ C d : ℕ, ∀ n S W : ℕ, S ≤ n → W ≤ S →
    Timed construct C d (header n S W) (unary (K n S W)) ∧
    ∀ available message : List Bool, available.length=n → weight available=S →
      message.length=K n S W →
      ∃ written : List Bool, written.length=n ∧ weight written=W ∧ Submask written available ∧
        Timed encoder C d (header n S W++available++message) written ∧
        Timed decoder C d (header n S W++written) message

noncomputable def log2 (x : ℝ) : ℝ := Real.log x/Real.log 2

noncomputable def entropy (p : ℝ) : ℝ := -p*log2 p-(1-p)*log2 (1-p)

end Prove2MeStrongWriteOnceMemory


