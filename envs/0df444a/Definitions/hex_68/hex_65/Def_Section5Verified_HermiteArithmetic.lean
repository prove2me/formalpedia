-- Prove2me | Definitions.hex_68.hex_65.Def_Section5Verified_HermiteArithmetic
-- name    : Section5Verified_HermiteArithmetic
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-08T10:20:03.085629+00:00
-- url     : https://prove2.me/theorems/6865f4d6-251e-54b2-917b-f549e8c626c6
-- title:
--   Finite signed arithmetic traces for Hermite loading
-- statement:
--   A straight-line signed integer evaluation model for the scalar Hermite profile. The input registers contain the degree, the sample index, two signs derived from the degree, and the threshold coin. The word-fit predicate records the size and nonzero-divisor conditions for exact finite-word arithmetic.
-- source:
--   Jain et al., Efficient Quantum Hermite Transform, https://arxiv.org/abs/2510.04929, Lemma 23 and its proof

import Mathlib
import Definitions.hex_7a.hex_73.Def_Section5Verified_HermiteTaggedPreparation

open QAlgorithms QuantumLTF.Example
set_option autoImplicit false

namespace Section5Verified.HermiteArithmetic

/-- One step of signed integer arithmetic, with register addresses as operands. -/
inductive Operation where
  | constant (a : ℤ)
  | neg (a : ℕ)
  | add (a b : ℕ)
  | mul (a b : ℕ)
  | div (a b : ℕ)
  | sqrt (a : ℕ)
  | select (test yes no : ℕ)

structure Instruction where
  op : Operation
  dst : ℕ

def Operation.eval (u : ℕ → ℤ) : Operation → ℤ
  | .constant a => a
  | .neg a => -u a
  | .add a b => u a + u b
  | .mul a b => u a * u b
  | .div a b => u a / u b
  | .sqrt a => Nat.sqrt (u a).natAbs
  | .select test yes no => if u test < 0 then u yes else u no

def Operation.fits (m : ℕ) (u : ℕ → ℤ) : Operation → Prop
  | .constant a => a.natAbs < 2^m
  | .neg _ => True
  | .add a b => (u a).natAbs+(u b).natAbs < 2^m
  | .mul a b => (u a).natAbs*(u b).natAbs < 2^m
  | .div a b => 0 < u b ∧ 2*(u b).natAbs ≤ 2^m ∧ (u a).natAbs+1 < 2^m
  | .sqrt a => 0 ≤ u a
  | .select _ _ _ => True

def Instruction.step (u : ℕ → ℤ) (i : Instruction) : ℕ → ℤ :=
  Function.update u i.dst (i.op.eval u)

def run (u : ℕ → ℤ) (code : List Instruction) : ℕ → ℤ := code.foldl Instruction.step u

def safe (m : ℕ) (u : ℕ → ℤ) : List Instruction → Prop
  | [] => True
  | i::is => i.op.fits m u ∧ safe m (i.step u) is

def initial {q p : ℕ} (k : ℕ) (z : Qubits q) (coins : Qubits p) : ℕ → ℤ
  | 0 => k
  | 1 => bitsValue z
  | 2 => if k%2=1 then -1 else 0
  | 3 => if (k/2)%2=1 then -1 else 0
  | 4 => bitsValue coins
  | _ => 0

end Section5Verified.HermiteArithmetic


