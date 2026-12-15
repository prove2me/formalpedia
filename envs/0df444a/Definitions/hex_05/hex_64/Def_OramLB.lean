-- Prove2me | Definitions.hex_05.hex_64.Def_OramLB
-- name    : OramLB
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-11T23:25:32.816905+00:00
-- url     : https://prove2.me/theorems/05641646-dc11-51ec-88fd-b6bb86e89798
-- title:
--   Oblivious cell-probe data structures and information transfer
-- statement:
--   # Oblivious cell-probe data structures and the information-transfer lower bound
--
--   Model of Larsen–Nielsen, "Yes, There is an Oblivious RAM Lower Bound!" (CRYPTO 2018,
--   eprint 2018/423, §2) and Jacob–Larsen–Nielsen, "Lower Bounds for Oblivious Data
--   Structures" (SODA 2019, arXiv 1810.10635, §2).
--
--   * A data structure has a finite random string `R` (drawn uniformly once, before any
--     operation; it may encode a random oracle), a server memory `Addr → Cell` and a client
--     state in `State` (between operations the client keeps only a `State`; the paper's
--     `m` bits of client memory are the hypothesis `Fintype.card State ≤ 2 ^ m`).
--   * Each operation runs a `Prog`: an adaptive sequence of *probes*. A probe of address
--     `a` reads the cell, overwrites it with a value computed from what was read, and
--     continues. All choices may depend arbitrarily on `R`, the client state, the operation
--     and all cell contents read so far (local computation is free; this is the paper's
--     decision tree, with "read cell `i`, write cell `j`" split into a probe of `i` and a probe
--     of `j`, which only increases the probe count by a factor ≤ 2 and is the convention of
--     JLN §2: "the reading and writing of a memory cell" is one probe).
--   * The adversary sees the access pattern: for each operation the list of addresses it
--     probed (operation boundaries are visible, as in LN Discussion 1).
--   * Cost: the expected total number of probes on a fixed sequence.
--
--   Security is stated only against the explicit *information-transfer threshold tests*
--   `itCount k d j pat ≥ t` (computable in time polynomial in the pattern length), so any
--   data structure that is computationally secure in the sense of LN Def. 4 / JLN Def. 1 for
--   running times polynomial in the security parameter satisfies the hypothesis (the advantage
--   bound `1/4` is the concrete `ε` of LN Def. 4 / JLN Def. 1). Correctness is failure probability
--   at most `1/32` per query; the papers start from `1/3` and reduce it to `1/32` by a majority
--   over `O(1)` independent copies, which changes the cost by a constant factor.
--
--   Operation `i` (0-based) of a sequence of `N = 2 ^ k` operations is leaf `i` of the perfect
--   binary tree of depth `k`. The internal node `(d, j)` (depth `d < k`, index `j < 2 ^ d`)
--   covers operations `[j·2^(k-d), (j+1)·2^(k-d))`; its left child the first half and its right
--   child the second half. A probe of address `a` made by operation `i` is *assigned* to node
--   `v` if the previous probe of `a` (in the global probe order) was made by an operation
--   `i'` in `v`'s left subtree and `i` is in `v`'s right subtree (equivalently, `v` is the
--   lowest common ancestor of the two leaves; probes whose previous probe is in the same
--   operation, or that have no previous probe, are assigned to no internal node).
--   `itCount k d j pat` is the number of probes assigned to `(d, j)`.
-- source:
--   Larsen–Nielsen, CRYPTO 2018, https://eprint.iacr.org/2018/423; Jacob–Larsen–Nielsen, SODA 2019, https://arxiv.org/abs/1810.10635

import Mathlib

/-!
# Oblivious cell-probe data structures and the information-transfer lower bound

Model of Larsen–Nielsen, "Yes, There is an Oblivious RAM Lower Bound!" (CRYPTO 2018,
eprint 2018/423, §2) and Jacob–Larsen–Nielsen, "Lower Bounds for Oblivious Data
Structures" (SODA 2019, arXiv 1810.10635, §2).

* A data structure has a finite random string `R` (drawn uniformly once, before any
  operation; it may encode a random oracle), a server memory `Addr → Cell` and a client
  state in `State` (between operations the client keeps only a `State`; the paper's
  `m` bits of client memory are the hypothesis `Fintype.card State ≤ 2 ^ m`).
* Each operation runs a `Prog`: an adaptive sequence of *probes*. A probe of address
  `a` reads the cell, overwrites it with a value computed from what was read, and
  continues. All choices may depend arbitrarily on `R`, the client state, the operation
  and all cell contents read so far (local computation is free; this is the paper's
  decision tree, with "read cell `i`, write cell `j`" split into a probe of `i` and a probe
  of `j`, which only increases the probe count by a factor ≤ 2 and is the convention of
  JLN §2: "the reading and writing of a memory cell" is one probe).
* The adversary sees the access pattern: for each operation the list of addresses it
  probed (operation boundaries are visible, as in LN Discussion 1).
* Cost: the expected total number of probes on a fixed sequence.

Security is stated only against the explicit *information-transfer threshold tests*
`itCount k d j pat ≥ t` (computable in time polynomial in the pattern length), so any
data structure that is computationally secure in the sense of LN Def. 4 / JLN Def. 1 for
running times polynomial in the security parameter satisfies the hypothesis (the advantage
bound `1/4` is the concrete `ε` of LN Def. 4 / JLN Def. 1). Correctness is failure probability
at most `1/32` per query; the papers start from `1/3` and reduce it to `1/32` by a majority
over `O(1)` independent copies, which changes the cost by a constant factor.

Operation `i` (0-based) of a sequence of `N = 2 ^ k` operations is leaf `i` of the perfect
binary tree of depth `k`. The internal node `(d, j)` (depth `d < k`, index `j < 2 ^ d`)
covers operations `[j·2^(k-d), (j+1)·2^(k-d))`; its left child the first half and its right
child the second half. A probe of address `a` made by operation `i` is *assigned* to node
`v` if the previous probe of `a` (in the global probe order) was made by an operation
`i'` in `v`'s left subtree and `i` is in `v`'s right subtree (equivalently, `v` is the
lowest common ancestor of the two leaves; probes whose previous probe is in the same
operation, or that have no previous probe, are assigned to no internal node).
`itCount k d j pat` is the number of probes assigned to `(d, j)`.
-/

open Finset

namespace OramLB

/-- One operation's adaptive probe program. `probe a f p`: read cell `a` (content `c`),
overwrite it with `f c`, continue with `p c`. `halt s o`: end the operation with new
client state `s` and output `o`. -/
inductive Prog (Addr Cell State Out : Type) : Type
  | halt : State → Out → Prog Addr Cell State Out
  | probe : Addr → (Cell → Cell) → (Cell → Prog Addr Cell State Out) →
      Prog Addr Cell State Out

namespace Prog
variable {Addr Cell State Out : Type} [DecidableEq Addr]

/-- Run a program on a memory: final memory, final client state, output, probed addresses. -/
def run : Prog Addr Cell State Out → (Addr → Cell) → (Addr → Cell) × State × Out × List Addr
  | halt s o, mem => (mem, s, o, [])
  | probe a f p, mem =>
      let x := (p (mem a)).run (Function.update mem a (f (mem a)))
      (x.1, x.2.1, x.2.2.1, a :: x.2.2.2)

end Prog

/-- An oblivious cell-probe data structure for operations `Op` with outputs `Out`. -/
structure DS (R Op Addr Cell State Out : Type) where
  /-- Initial memory and client state (may depend on the random string). -/
  init : R → (Addr → Cell) × State
  /-- The program run for an operation, given the random string and the client state. -/
  prog : R → State → Op → Prog Addr Cell State Out

namespace DS
variable {R Op Addr Cell State Out : Type} [DecidableEq Addr]

/-- Run a list of operations from a given memory and state: for each operation, the
list of probed addresses and the output. -/
def go (D : DS R Op Addr Cell State Out) (r : R) :
    (Addr → Cell) → State → List Op → List (List Addr × Out)
  | _, _, [] => []
  | mem, s, op :: ops =>
      let x := (D.prog r s op).run mem
      (x.2.2.2, x.2.2.1) :: D.go r x.1 x.2.1 ops

/-- Run from the initial memory and state. -/
def trace (D : DS R Op Addr Cell State Out) (r : R) (ops : List Op) : List (List Addr × Out) :=
  D.go r (D.init r).1 (D.init r).2 ops

/-- The access pattern (what the adversary sees). -/
def pattern (D : DS R Op Addr Cell State Out) (r : R) (ops : List Op) : List (List Addr) :=
  (D.trace r ops).map Prod.fst

/-- The outputs. -/
def answers (D : DS R Op Addr Cell State Out) (r : R) (ops : List Op) : List Out :=
  (D.trace r ops).map Prod.snd

/-- Total number of probes. -/
def cost (D : DS R Op Addr Cell State Out) (r : R) (ops : List Op) : ℕ :=
  ((D.pattern r ops).map List.length).sum

end DS

/-! ### Uniform probability over the random string -/

/-- Probability of an event under the uniform distribution on a finite type. -/
noncomputable def uprob (R : Type) [Fintype R] (E : R → Prop) : ℝ :=
  by classical exact ((univ.filter E).card : ℝ) / Fintype.card R

/-- Expectation under the uniform distribution on a finite type. -/
noncomputable def uexp (R : Type) [Fintype R] (f : R → ℝ) : ℝ :=
  (∑ r, f r) / Fintype.card R

/-! ### Information transfer -/

/-- The probes of a pattern in global order, each tagged with the index of its operation. -/
def probes {Addr : Type} (pat : List (List Addr)) : List (ℕ × Addr) :=
  (pat.zipIdx.map fun x => x.1.map fun a => (x.2, a)).flatten

/-- Number of probes assigned to the internal node `(d, j)` of the depth-`k` tree
(`d < k`; see the module docstring). -/
def itCount {Addr : Type} [DecidableEq Addr] (k d j : ℕ) (pat : List (List Addr)) : ℕ :=
  let fl := probes pat
  (List.range fl.length).countP fun p =>
    match fl[p]? with
    | none => false
    | some (i, a) =>
      match ((fl.take p).filter fun q => decide (q.2 = a)).getLast? with
      | none => false
      | some (i', _) =>
        decide (i' / 2 ^ (k - d) = j ∧ i / 2 ^ (k - d) = j ∧
          i' / 2 ^ (k - d - 1) ≠ i / 2 ^ (k - d - 1))

/-! ### Security and correctness -/

/-- Indistinguishability against the information-transfer threshold tests, with advantage
at most `ε`, for any two operation sequences of length `2 ^ k`. -/
def ITSecure {R Op Addr Cell State Out : Type} [Fintype R] [DecidableEq Addr]
    (D : DS R Op Addr Cell State Out) (k : ℕ) (ε : ℝ) : Prop :=
  ∀ y z : List Op, y.length = 2 ^ k → z.length = 2 ^ k → ∀ d j t : ℕ,
    |uprob R (fun r => t ≤ itCount k d j (D.pattern r y)) -
      uprob R (fun r => t ≤ itCount k d j (D.pattern r z))| ≤ ε

/-- A data-structure problem: which operations are queries, and the correct output of the
last operation of a nonempty history. -/
structure Problem (Op Out : Type) where
  isQuery : Op → Prop
  spec : List Op → Out

/-- Failure probability at most `δ`: on every sequence of `N` operations, every query is
answered correctly except with probability at most `δ` over the random string. -/
def Correct {R Op Addr Cell State Out : Type} [Fintype R] [DecidableEq Addr]
    (D : DS R Op Addr Cell State Out) (P : Problem Op Out) (N : ℕ) (δ : ℝ) : Prop :=
  ∀ ops : List Op, ops.length = N → ∀ (i : ℕ) (op : Op), ops[i]? = some op →
    P.isQuery op →
      uprob R (fun r => (D.answers r ops)[i]? ≠ some (P.spec (ops.take (i + 1)))) ≤ δ

/-! ### The concrete problems -/

/-- Array maintenance on `n` entries of `r` bits (LN Def. 1). -/
inductive ArrOp (n r : ℕ) : Type
  | write : Fin n → Fin (2 ^ r) → ArrOp n r
  | read : Fin n → ArrOp n r
  deriving DecidableEq

def zeroWord (r : ℕ) : Fin (2 ^ r) := ⟨0, Nat.two_pow_pos r⟩

/-- Current content of entry `a` after a history (all entries start at `0̄`). -/
def arrValue {n r : ℕ} (a : Fin n) (ops : List (ArrOp n r)) : Fin (2 ^ r) :=
  ops.foldl (fun v op => match op with
    | ArrOp.write b x => if b = a then x else v
    | ArrOp.read _ => v) (zeroWord r)

def arrayProblem (n r : ℕ) : Problem (ArrOp n r) (Fin (2 ^ r)) where
  isQuery op := ∃ a, op = ArrOp.read a
  spec ops := match ops.getLast? with
    | some (ArrOp.read a) => arrValue a ops.dropLast
    | _ => zeroWord r

/-- Stack / queue operations on `r`-bit elements (JLN §2.1–2.2). -/
inductive SQOp (r : ℕ) : Type
  | push : Fin (2 ^ r) → SQOp r
  | pop : SQOp r
  deriving DecidableEq

/-- Stack content (top first) after a history; `pop` on an empty stack is a no-op. -/
def stackContent {r : ℕ} : List (SQOp r) → List (Fin (2 ^ r)) :=
  List.foldl (fun st op => match op with
    | SQOp.push v => v :: st
    | SQOp.pop => st.tail) []

/-- Queue content (front first) after a history; `pop` (dequeue) on an empty queue is a
no-op. -/
def queueContent {r : ℕ} : List (SQOp r) → List (Fin (2 ^ r)) :=
  List.foldl (fun q op => match op with
    | SQOp.push v => q ++ [v]
    | SQOp.pop => q.tail) []

/-- Stack: `pop` returns the top element (or `0̄` if the stack is empty). -/
def stackProblem (r : ℕ) : Problem (SQOp r) (Fin (2 ^ r)) where
  isQuery op := op = SQOp.pop
  spec ops := ((stackContent ops.dropLast).head?).getD (zeroWord r)

/-- Queue: `pop` (dequeue) returns the front element (or `0̄` if the queue is empty). -/
def queueProblem (r : ℕ) : Problem (SQOp r) (Fin (2 ^ r)) where
  isQuery op := op = SQOp.pop
  spec ops := ((queueContent ops.dropLast).head?).getD (zeroWord r)

/-- The hard sequence `write(0, 0̄), read(0), write(0, 0̄), read(0), …` of length `N`
(LN §3). -/
def arrHard (n r N : ℕ) (h0 : 0 < n) : List (ArrOp n r) :=
  (List.range N).map fun i =>
    if i % 2 = 0 then ArrOp.write ⟨0, h0⟩ (zeroWord r) else ArrOp.read ⟨0, h0⟩

/-- The hard sequence `push(0̄), pop, push(0̄), pop, …` of length `N` (JLN §2.1). -/
def sqHard (r N : ℕ) : List (SQOp r) :=
  (List.range N).map fun i => if i % 2 = 0 then SQOp.push (zeroWord r) else SQOp.pop

/-- The tree depths used by the array bound: `d < k` such that the `L = 2^(k-d-1)` planted
writes in the left subtree of a depth-`d` node (read back in the right subtree) carry
`X = r·L` bits with `16 m ≤ X` and `1024 ≤ X`. -/
def arrDepths (k m r : ℕ) : Finset ℕ :=
  (range k).filter fun d => 16 * m ≤ r * 2 ^ (k - d - 1) ∧ 1024 ≤ r * 2 ^ (k - d - 1)

/-- The tree depths used by the stack/queue bound (`L = 2^(k-d-1)` pops). -/
def sqDepths (k m r : ℕ) : Finset ℕ :=
  (range k).filter fun d => 16 * m ≤ r * 2 ^ (k - d - 1) ∧ 1024 ≤ r * 2 ^ (k - d - 1)

end OramLB


