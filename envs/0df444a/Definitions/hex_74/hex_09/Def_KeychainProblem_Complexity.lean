-- Prove2me | Definitions.hex_74.hex_09.Def_KeychainProblem_Complexity
-- name    : KeychainProblem_Complexity
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:37:31.640597+00:00
-- url     : https://prove2.me/theorems/7409a15c-d8e2-5987-a6b4-21cdc8d251aa
-- title:
--   Computational model: codes, polynomial time, P ≠ NP, fair coins, oracle algorithms
-- statement:
--   The computational model fixed for the whole mission (the paper uses these notions without defining them).
--
--   1. **Codes.** Instances and outputs are written as bit strings by a prefix-free code of naturals (binary), rationals (sign, numerator, denominator) and lists (length first). Every size parameter (numbers of keys, keychains, scenarios, buyers, items) is written in **unary**, so the code length is at least the paper's size parameters.
--   2. **Polynomial time** is the published `CookPvsNP.PolyTimeComputable`: a one-tape Turing machine computing $f$ within $|x|^k+k$ steps. **$P\neq NP$** is `CookPvsNP.P Bool ≠ CookPvsNP.NP Bool`.
--   3. **Randomized algorithms** read the input $x$ paired with $|x|^k+k$ fair coins; expectations are averages over all coin strings.
--   4. **Oracle algorithms** are polynomial-time next-message functions on transcripts: from the transcript they either answer or ask a query, and the self-delimited query and the oracle's answer are appended. Such an algorithm runs in polynomial time when it answers within $|x|^k+k$ rounds while every transcript has length at most $|x|^k+k$.
-- source:
--   Deo-Campo Vuong, Kleinberg, Prasad, Xiao and Xu, The Keychain Problem, arXiv:2509.06187v2, polynomial time, P ≠ NP, randomized and oracle algorithms (pp. 6, 9, 10, 15, 16)

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs

namespace KeychainProblem

/-!
# Computational model of the mission: encodings, polynomial time, `P ≠ NP`, coins, oracles

Deo-Campo Vuong, Kleinberg, Prasad, Xiao and Xu, *The Keychain Problem: On Minimizing the
Opportunity Cost of Uncertainty*, arXiv:2509.06187v2. The paper uses "polynomial time",
"P ≠ NP", randomized algorithms (the (1 − 1/e) results, pp. 10, 15) and oracle access to
valuations (Definition 2, p. 9; Definitions 13–15, p. 35) without defining them. This module
fixes one model for the whole mission.

**Formalization Note.**
* Every instance and every output is written as a bit string through the prefix-free code
  `Code.enc`: naturals in binary (each bit doubled, then a terminator), rationals as sign,
  numerator and denominator, lists preceded by their length. Sizes of index sets (number of
  keys, keychains, scenarios, buyers, items, …) are always written in **unary**, through bit
  vectors or `unary`, so that the length of an instance's code is at least the paper's size
  parameters (`n`, `m`, `|S|`): a time bound polynomial in the code length is then the paper's
  `O(POLY(n, m, |S|))` in the bit model (numbers are rationals of arbitrary length).
* Polynomial time is the published `CookPvsNP.PolyTimeComputable` (one-tape Turing machines,
  `|x|^k + k` steps) on `List Bool → List Bool`. `P ≠ NP` is `CookPvsNP.P Bool ≠ CookPvsNP.NP Bool`.
* A randomized algorithm reads its input `x` and a string of `|x|^k + k` fair coins; its
  expected value is the average over all coin strings (`coinAvg`).
* An oracle algorithm is a polynomial-time next-message function on transcripts: from the
  transcript `T` it either answers (`true :: out`) or asks the query `q` (`false :: q`), and the
  transcript is extended by the self-delimited query and the oracle's answer. It runs in
  polynomial time when it halts within `|x|^k + k` rounds while every transcript has length at
  most `|x|^k + k` (so the total work, reading the answers included, is polynomial in `|x|`).
-/

/-- Prefix-free binary code of a natural number: the bits of `k` (least significant first), each
written as `true, b`, followed by `false`. -/
def encNat (k : ℕ) : List Bool :=
  (Nat.bits k).flatMap (fun b => [true, b]) ++ [false]

/-- Self-delimiting copy of a bit string: each bit `b` as `true, b`, then `false, false`. -/
def selfDelim (x : List Bool) : List Bool :=
  x.flatMap (fun b => [true, b]) ++ [false, false]

/-- Pairing of two bit strings: the self-delimited first string followed by the second. -/
def pairEnc (x y : List Bool) : List Bool :=
  selfDelim x ++ y

/-- Structured data written as bit strings: naturals, rationals and lists. -/
inductive Code where
  | nat : ℕ → Code
  | rat : ℚ → Code
  | list : List Code → Code

/-- The prefix-free bit-string code of a `Code` (tags `00` natural, `01` rational, `1` list). -/
def Code.enc : Code → List Bool
  | .nat k => false :: false :: encNat k
  | .rat q => false :: true :: (decide (q.num < 0) :: (encNat q.num.natAbs ++ encNat q.den))
  | .list l => true :: (encNat l.length ++ (l.attach.map (fun c => Code.enc c.1)).flatten)
decreasing_by
  have := List.sizeOf_lt_of_mem c.2
  simp_wf
  omega

/-- A size `k` written in unary (a list of `k` zeros). -/
def unary (k : ℕ) : Code := .list (List.replicate k (.nat 0))

/-- A Boolean as a code. -/
def boolCode (b : Bool) : Code := .nat (if b then 1 else 0)

/-- A subset of `Fin n` as its membership bit vector (length `n`). -/
def setCode {n : ℕ} (S : Finset (Fin n)) : Code :=
  .list (List.ofFn (fun i => boolCode (decide (i ∈ S))))

/-- An optional index (`none` is the empty list). -/
def optCode {n : ℕ} : Option (Fin n) → Code
  | none => .list []
  | some i => .list [.nat i.val]

/-- A Boolean matrix `Fin a → Fin b → Bool` row by row. -/
def boolMatCode {a b : ℕ} (M : Fin a → Fin b → Bool) : Code :=
  .list (List.ofFn (fun i => .list (List.ofFn (fun j => boolCode (M i j)))))

/-- A rational matrix `Fin a → Fin b → ℚ` row by row. -/
def ratMatCode {a b : ℕ} (M : Fin a → Fin b → ℚ) : Code :=
  .list (List.ofFn (fun i => .list (List.ofFn (fun j => .rat (M i j)))))

/-- A rational vector `Fin a → ℚ`. -/
def ratVecCode {a : ℕ} (v : Fin a → ℚ) : Code :=
  .list (List.ofFn (fun i => .rat (v i)))

/-- Polynomial-time computability of a function on bit strings: the published
`CookPvsNP.PolyTimeComputable` (a one-tape Turing machine halting within `|x|^k + k` steps). -/
def PolyTime (f : List Bool → List Bool) : Prop :=
  CookPvsNP.PolyTimeComputable f

/-- The hypothesis `P ≠ NP`, for languages over `{0, 1}` (published `CookPvsNP.P`, `CookPvsNP.NP`). -/
def PneNP : Prop :=
  CookPvsNP.P Bool ≠ CookPvsNP.NP Bool

/-- Number of fair coins a randomized algorithm with exponent `k` reads on input `x`. -/
def coinLen (k : ℕ) (x : List Bool) : ℕ :=
  x.length ^ k + k

/-- Average of `F` over all `2^ℓ` coin strings of length `ℓ` (fair coins). -/
noncomputable def coinAvg (ℓ : ℕ) (F : (Fin ℓ → Bool) → ℝ) : ℝ :=
  (∑ r : Fin ℓ → Bool, F r) / (2 : ℝ) ^ ℓ

/-- Output of a randomized algorithm `A` on input `x` with coin string `r`. -/
def randRun (A : List Bool → List Bool) (x : List Bool) {ℓ : ℕ} (r : Fin ℓ → Bool) :
    List Bool :=
  A (pairEnc x (List.ofFn r))

/-- One round of an oracle algorithm with next-message function `next` and oracle `O` on the
transcript `T`: a query `false :: q` appends the self-delimited query and answer; an answer or a
malformed message leaves the transcript unchanged. -/
def oracleStep (next O : List Bool → List Bool) (T : List Bool) : List Bool :=
  match next T with
  | false :: q => T ++ selfDelim q ++ selfDelim (O q)
  | _ => T

/-- The transcript after `i` rounds, starting from the input `x`. -/
def oracleTrace (next O : List Bool → List Bool) (x : List Bool) (i : ℕ) : List Bool :=
  (oracleStep next O)^[i] x

/-- The oracle algorithm `next` with oracle `O` on input `x` answers `out` within `R` rounds,
every transcript up to that round having length at most `R`. -/
def OracleOutputs (next O : List Bool → List Bool) (x : List Bool) (R : ℕ) (out : List Bool) :
    Prop :=
  ∃ i ≤ R, next (oracleTrace next O x i) = true :: out ∧
    ∀ j ≤ i, (oracleTrace next O x j).length ≤ R

end KeychainProblem


