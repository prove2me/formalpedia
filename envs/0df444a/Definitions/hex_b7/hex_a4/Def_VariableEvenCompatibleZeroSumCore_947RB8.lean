-- Prove2me | Definitions.hex_b7.hex_a4.Def_VariableEvenCompatibleZeroSumCore_947RB8
-- name    : VariableEvenCompatibleZeroSumCore_947RB8
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T18:31:12.368484+00:00
-- url     : https://prove2.me/theorems/b7a4d9dc-dea1-5138-98a1-8e1cdd6c2b6b
-- title:
--   Core Lean 4 Definitions for Complete Characterization of Variable-Size Even Involution-Compatible Zero-Sum Partitions of Finite Abelian Groups
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Complete Characterization of Variable-Size Even Involution-Compatible Zero-Sum Partitions of Finite Abelian Groups** (`ARR-2026-54S4DN3GFX947RB8`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/VariableEvenCompatibleZeroSumCore.lean` ([AIRR.SCIENCE record `ARR-2026-54S4DN3GFX947RB8`](https://airr.science/papers/ARR-2026-54S4DN3GFX947RB8/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Characterization of Variable-Size Even Involution-Compatible Zero-Sum Partitions of Finite Abelian Groups", AIRR.SCIENCE record ARR-2026-54S4DN3GFX947RB8, https://airr.science/papers/ARR-2026-54S4DN3GFX947RB8/ (DOI: 10.5281/zenodo.24731620) â€” src/lean/VariableEvenCompatibleZeroSumCore.lean (definitions)

/-
VariableEvenCompatibleZeroSumCore.lean
Standalone, Mathlib-free, strictly constructive Lean 4.36.0 formalization for Frontier F30
(ARR-2026-54S4DN3GFX947RB8):
"Complete Characterization of Variable-Size Even Involution-Compatible Zero-Sum Partitions
of Finite Abelian Groups"

Scope:
  1. Abstract algebraic proofs (zero-axiom) of:
     - the Elementary-Abelian-Quotient (n - 2) barrier (Lemma 2.1(4)),
     - the Case 1 seeding identities F(u) and -F(u) (Lemma 3.1),
     - the Case 3 Universal 4-Coset (6,6)-Splitting Lemma (Lemma 5.1).
  2. Constructive arithmetic and feasibility bounds for:
     - Case 1 (|I(Q)| = 1) cyclic pair-packing demands,
     - Case 2 (|I(Q)| >= 3, exp(Q) > 2) coset/pair quota feasibility (M >= 2K, L_j <= U_j,
       sum L_j <= 2K <= sum U_j, and good-orbit count >= K + 1 for M >= 2K + 2),
     - Case 3 (Q ~= Z_2^s, s >= 4) complete Hall Min-Cut inequalities across |X| = 1, 2
       for both 3p <= K and K < 3p <= 2K.
  3. Concrete zero-axiom decidable certificates witnessing the sharp boundary dichotomies:
     - Z_2^3 has no 6-element zero-sum subset (certifying (6,6,4) impossible in Z_2^4 and
       Z_2^2 x Z_4 at h = (0,0,2)),
     - Z_8 has nonzero total sum (certifying (8,4,4) and (8,8) impossible in Z_2 x Z_8 at h = (1,0)),
     - explicit h-compatible zero-sum (6,6,4)-partition of Z_2^2 x Z_4 at h = (0,1,0).

All public theorems are strictly constructive: 0 Classical.choice, 0 sorryAx, 0 Lean.ofReduceBool.
-/

namespace VariableEvenCompatibleZeroSumCore

/-! ## Section 1: Abstract Algebraic Identities (Zero-Axiom) -/

/-- Minimal Abelian group structure (Mathlib-free). -/
structure AbelianGroup (α : Type) where
  zero : α
  add : α → α → α
  neg : α → α
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero

/-- Minimal exponent-2 Abelian group structure (elementary Abelian 2-group). -/
structure ElemAbelian2 (α : Type) where
  zero : α
  add : α → α → α
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_self : ∀ a, add a a = zero

/-! ## Section 2: Case 1 (|I(Q)| = 1) Arithmetical Feasibility Bounds -/

/-! ## Section 3: Case 2 (|I(Q)| >= 3, exp(Q) > 2) Quota & Good-Orbit Bounds -/

/-- Lower quota L(r) = max(0, ceil((r/2 - M)/2)) never exceeds upper quota U(r) = min(K, r/4). -/
def case2Lower (M r : Nat) : Nat :=
  if r / 2 ≤ M then 0 else (r / 2 - M + 1) / 2

def case2Upper (K r : Nat) : Nat :=
  min K (r / 4)

/-! ## Section 4: Case 3 (Q ~= Z_2^s, s >= 4) Complete Hall Min-Cut Inequalities -/

/-! ## Section 5: Zero-Axiom Concrete Boundary Certificates -/

/-- Decidable certificate 3: Full verification of an explicit h-compatible zero-sum
(6, 6, 4)-partition of Gamma = Z_2 x Z_2 x Z_4 (order 16) at h = (0, 1, 0),
where Q ~= Z_2 x Z_4 has exp(Q) = 4 > 2 (escaping the n - 2 barrier!). -/
def z224_b1 : List (Nat × Nat × Nat) :=
  [(0,0,0), (1,0,0), (0,0,2), (1,0,2), (0,0,1), (0,0,3)]

def z224_b2 : List (Nat × Nat × Nat) :=
  [(0,1,0), (1,1,0), (0,1,2), (1,1,2), (1,0,1), (1,0,3)]

def z224_b3 : List (Nat × Nat × Nat) :=
  [(0,1,1), (0,1,3), (1,1,1), (1,1,3)]

def z224_sum (blk : List (Nat × Nat × Nat)) : Nat × Nat × Nat :=
  let s := blk.foldl (fun (a, b, c) (x, y, z) => (a + x, b + y, c + z)) (0, 0, 0)
  (s.1 % 2, s.2.1 % 2, s.2.2 % 4)

def z224_h_compat (blk : List (Nat × Nat × Nat)) : Bool :=
  blk.all fun (a, b, c) => !(blk.contains (a, (b + 1) % 2, c))

def z224_all_elems : List (Nat × Nat × Nat) :=
  [(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,0),(0,1,1),(0,1,2),(0,1,3),
   (1,0,0),(1,0,1),(1,0,2),(1,0,3),(1,1,0),(1,1,1),(1,1,2),(1,1,3)]

end VariableEvenCompatibleZeroSumCore


