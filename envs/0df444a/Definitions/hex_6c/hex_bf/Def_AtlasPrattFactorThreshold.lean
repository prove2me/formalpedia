-- Prove2me | Definitions.hex_6c.hex_bf.Def_AtlasPrattFactorThreshold
-- name    : AtlasPrattFactorThreshold
-- status  : Definition
-- author  : @Brian Carpenter
-- created : 2026-12-15T04:12:46.940656+00:00
-- url     : https://prove2.me/theorems/6cbfbdc9-7599-5c4c-ba2b-05de61d14394
-- title:
--   Stack checker for two-sided bounded-factor certificates
-- statement:
--   A total bit-string encoding of a natural number n and threshold b, judging whether n ≥ 2 has a prime divisor at most b. The postfix program pushes 2, combines two factorizations by multiplication, or certifies that one plus a certified product is prime using a modular Lucas witness. Operands of arithmetic steps are capped by the input integer. The result is the label computed from a fully checked factor list, or rejection. Malformed inputs denote (1,0).
-- source:
--   TCS500 #441, P versus NP intersect coNP, https://prove2.me/theorems/43bf2707-49ec-5c11-8561-1846942af149 . For recursive primality certificates see V. R. Pratt, Every Prime Has a Succinct Certificate, SIAM Journal on Computing 4 (1975), 214–220, https://doi.org/10.1137/0204018 .

import Definitions.hex_59.hex_d0.Def_TCS500_A_Foundations
import Mathlib.NumberTheory.LucasPrimality

namespace AtlasPratt
open AtlasA

def number : Bits → Nat
  | [] => 0
  | b :: bs => Nat.bit b (number bs)

def digits (w n : Nat) : Bits := (List.range w).map n.testBit

/-- The header counts the bits in the first little-endian operand. The rest
is the threshold. A malformed pair denotes the instance (1,0). -/
def operands (x : Bits) : Nat × Nat :=
  let w := (x.takeWhile id).length
  match x.drop w with
  | false :: body => if w ≤ body.length then (number (body.take w),number (body.drop w)) else (1,0)
  | _ => (1,0)

def threshold : Lang := fun x =>
  let (n,b) := operands x
  2 ≤ n ∧ ∃ p : Nat, p.Prime ∧ p ∣ n ∧ p ≤ b

inductive Op where
  | two | mul | lucas (a : Nat)
  deriving DecidableEq

def readOps (w : Nat) : Nat → Bits → Option (List Op)
  | 0, raw => if raw.isEmpty then some [] else none
  | _+1, [] => some []
  | k+1, false :: s => (readOps w k s).map (.two :: ·)
  | k+1, true :: false :: s => (readOps w k s).map (.mul :: ·)
  | k+1, true :: true :: s => if w ≤ s.length then
      (readOps w k (s.drop w)).map (.lucas (number (s.take w)) :: ·) else none
  | _+1, [true] => none

abbrev Stack := List (List Nat)

def step (cap : Nat) : Op → Stack → Option Stack
  | .two, S => if 2 ≤ cap then some ([2] :: S) else none
  | .mul, B :: A :: S =>
      if A.prod * B.prod ≤ cap then some ((A ++ B) :: S) else none
  | .lucas a, A :: S =>
      let p := A.prod + 1
      if p ≤ cap ∧ a < p ∧ (a : ZMod p) ^ (p-1) = 1 ∧
          A.all (fun q => decide ((a : ZMod p) ^ ((p-1)/q) ≠ 1)) then some ([p] :: S) else none
  | _, _ => none

def check (x cert : Bits) : Option Bool := do
  let (n,b) := operands x
  if n < 2 then return ← if cert.isEmpty then some false else none
  let ops ← readOps x.length cert.length cert
  let [A] ← ops.foldlM (fun S op => step n op S) [] | none
  if A.prod = n then return A.any fun p => decide (p ≤ b) else none

/-- The polynomial certificate budget, in bits of the actual serialization. -/
def budget (w : Nat) := 4 * (w+1) * (w+2)

/-- At each position, guess a continuation flag and then a payload bit.
The first unset flag or the budget terminates the word. -/
def guess : Nat → (Nat → Bool) → Bits
  | 0, _ => []
  | k+1, ch => if ch 0 then ch 1 :: guess k (fun i => ch (i+2)) else []

end AtlasPratt

def AtlasPrattFactorThreshold := AtlasPratt.threshold


