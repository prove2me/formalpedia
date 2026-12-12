-- Prove2me | Definitions.hex_2b.hex_c5.Def_LovaszTriangleFree_830A0G
-- name    : LovaszTriangleFree_830A0G
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T00:38:37.874596+00:00
-- url     : https://prove2.me/theorems/2bc564a4-2d1c-584f-be0b-c3c54da58142
-- title:
--   Core Lean 4 Definitions for Exact Lovasz theta(Gbar) Thresholds in Triangle-Free Graphs: Gauss-Dickson Quartic Rigidity, the Binary Weil-Kloosterman
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Lovasz theta(Gbar) Thresholds in Triangle-Free Graphs: Gauss-Dickson Quartic Rigidity, the Binary Weil-Kloosterman Family U(16^k), Exhaustive Circulant Minimality at n=40, and a Certified 36-Vertex Record** (`ARR-2026-4JBKA025H7830A0G`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/LovaszTriangleFree.lean` ([AIRR.SCIENCE record `ARR-2026-4JBKA025H7830A0G`](https://airr.science/papers/ARR-2026-4JBKA025H7830A0G/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Lovasz theta(Gbar) Thresholds in Triangle-Free Graphs: Gauss-Dickson Quartic Rigidity, the Binary Weil-Kloosterman Family U(16^k), Exhaustive Circulant Mi", AIRR.SCIENCE record ARR-2026-4JBKA025H7830A0G, https://airr.science/papers/ARR-2026-4JBKA025H7830A0G/ — src/lean/LovaszTriangleFree.lean (definitions)

/-
  LovaszTriangleFree.lean — Standalone Mathlib-free Lean 4.36.0 Formalization
  "Exact Lovász θ(Ḡ) Thresholds in Triangle-Free Graphs: Gauss–Dickson Quartic Rigidity,
   the Binary Weil–Kloosterman Family U(16^k), Exhaustive Circulant Minimality at n=40,
   and a Certified 36-Vertex Record"

  Author: Lluis Eriksson (Independent Researcher, Östersund, Sweden)
  Compiles cleanly under Lean 4.36.0 with `-DwarningAsError=true`, zero Mathlib imports,
  zero `sorry`, and zero custom axioms.
-/

namespace LovaszTriangleFree

/-! ### Group I: Universal Classification, Algebraic, Spectral-Moment & Asymptotic Theorems -/

/-- Gauss-period quartic polynomial for G_41 = Cay(F_41, H_4): f(x) = x^4 + x^3 - 15x^2 + 18x - 4. -/
def g41Poly (x : Int) : Int :=
  x * x * x * x + x * x * x - 15 * x * x + 18 * x - 4

/-- Minimal Init-only commutative ring interface for non-vacuous polymorphic ring proofs. -/
structure CommRingLite (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- Explicit 4-element finite field F_4 = {0, 1, w, w^2} demonstrating non-vacuity of T6. -/
inductive F4 where
  | z | o | w | w2
  deriving DecidableEq

def F4.add : F4 → F4 → F4
  | .z, y => y
  | x, .z => x
  | .o, .o => .z | .o, .w => .w2 | .o, .w2 => .w
  | .w, .o => .w2 | .w, .w => .z | .w, .w2 => .o
  | .w2, .o => .w | .w2, .w => .o | .w2, .w2 => .z

def F4.mul : F4 → F4 → F4
  | .z, _ => .z | _, .z => .z
  | .o, y => y | x, .o => x
  | .w, .w => .w2 | .w, .w2 => .o
  | .w2, .w => .o | .w2, .w2 => .w

def F4.ring : CommRingLite F4 where
  zero := .z
  one := .o
  add := F4.add
  neg := id
  mul := F4.mul
  add_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  add_comm := by intro a b; cases a <;> cases b <;> rfl
  zero_add := by intro a; cases a <;> rfl
  add_left_neg := by intro a; cases a <;> rfl
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  mul_comm := by intro a b; cases a <;> cases b <;> rfl
  one_mul := by intro a; cases a <;> rfl
  left_distrib := by intro a b c; cases a <;> cases b <;> cases c <;> rfl

/-! ### Group II: Exhaustive Kernel-`decide` Structural & Primal Certificates on G_17, G_41, G_40, G_36 -/

/-- Circulant adjacency test on Z_n given generator list S. -/
def circAdj (n : Nat) (S : List Nat) (u v : Nat) : Bool :=
  let diff := (v + n - u) % n
  S.contains diff

/-- Exhaustive check that a circulant Cay(Z_n, S) is loopless, symmetric, d-regular, and triangle-free. -/
def checkCirculantTF (n d : Nat) (S : List Nat) : Bool :=
  let loopless := !(S.contains 0)
  let sym := S.all (fun s => S.contains ((n - s) % n))
  let degOk := S.length == d
  let triFree := S.all (fun a => S.all (fun b => !(S.contains ((a + b) % n))))
  loopless && sym && degOk && triFree

def H4_17 : List Nat := [1, 4, 13, 16]
def H4_41 : List Nat := [1, 4, 10, 16, 18, 23, 25, 31, 37, 40]
def S40_champ : List Nat := [1, 5, 7, 9, 17, 20, 23, 31, 33, 35, 39]

/-- Exact 5-class equitable partition of F_41 into {0} and the 4 cosets of H_4 (g = 6 primitive root). -/
def g41Coset (v : Nat) : Nat :=
  if v == 0 then 0
  else if H4_41.contains v then 1
  else if H4_41.contains ((v * 7) % 41) then 2   -- 6^{-1} ≡ 7 mod 41 => coset 6*H4
  else if H4_41.contains ((v * 8) % 41) then 3   -- 6^{-2} ≡ 8 mod 41 => coset 36*H4
  else 4

def g41M5 : Array (Array Int) :=
  #[#[0, 10, 0, 0, 0],
    #[1,  0, 4, 3, 2],
    #[0,  4, 2, 2, 2],
    #[0,  3, 2, 3, 2],
    #[0,  2, 2, 2, 4]]

/-- Check that every vertex v ∈ F_41 has exact neighbor counts matching row `g41Coset v` of g41M5,
    and verify Cayley-Hamilton (M5 - 10 I)(M5^4 + M5^3 - 15 M5^2 + 18 M5 - 4 I) = 0. -/
def matMul5 (A B : Array (Array Int)) : Array (Array Int) :=
  Array.ofFn (n := 5) fun i =>
    Array.ofFn (n := 5) fun j =>
      (List.range 5).foldl (fun acc k => acc + A[i.1]![k]! * B[k]![j.1]!) 0

def matAdd5 (cA : Int) (A : Array (Array Int)) (cB : Int) (B : Array (Array Int)) : Array (Array Int) :=
  Array.ofFn (n := 5) fun i =>
    Array.ofFn (n := 5) fun j =>
      cA * A[i.1]![j.1]! + cB * B[i.1]![j.1]!

def id5 : Array (Array Int) :=
  Array.ofFn (n := 5) fun i =>
    Array.ofFn (n := 5) fun j => if i.1 == j.1 then 1 else 0

def checkG41EquitableAndMinPoly : Bool :=
  let eqOk := (List.range 41).all fun v =>
    let ci := g41Coset v
    (List.range 5).all fun cj =>
      let cnt := H4_41.foldl (fun acc s => if g41Coset ((v + s) % 41) == cj then acc + 1 else acc) 0
      (cnt : Int) == g41M5[ci]![cj]!
  let M1 := g41M5
  let M2 := matMul5 M1 M1
  let M3 := matMul5 M2 M1
  let M4 := matMul5 M3 M1
  let fM := matAdd5 1 (matAdd5 1 (matAdd5 1 (matAdd5 1 M4 1 M3) (-15) M2) 18 M1) (-4) id5
  let factor := matAdd5 1 M1 (-10) id5
  let prod := matMul5 factor fM
  let zeroOk := (List.range 5).all fun i => (List.range 5).all fun j => prod[i]![j]! == 0
  eqOk && zeroOk

/-- Exact 36-vertex adjacency bitmasks of our certified record graph G_36 (n = 36, m = 148 edges). -/
def masks36 : Array Nat :=
  #[51743297540, 2240292096, 5133828993, 39296467584, 71915008, 26375905536,
    4496690560, 27918417996, 35437711462, 20401367068, 52113211474, 43237048896,
    15050211601, 38789972514, 40013922480, 2550924552, 1753221264, 37317247040,
    9139438145, 31138676754, 1346385024, 7520390177, 17317626136, 56136892418,
    17850980354, 11953767436, 1342177403, 54632513, 76728324, 17237036,
    104416000, 35820162, 11038796, 34347168, 29886113, 8547593]

def bitSet (m k : Nat) : Bool := ((m >>> k) &&& 1) == 1

def checkG36TriangleFree : Bool :=
  let n := 36
  let symAndLoop := (List.range n).all fun u =>
    let mu := masks36[u]!
    !(bitSet mu u) &&
    (List.range n).all fun v =>
      bitSet mu v == bitSet masks36[v]! u
  let edgeSum := (List.range n).foldl (fun acc u =>
    acc + (List.range n).foldl (fun c v => if bitSet masks36[u]! v then c + 1 else c) 0) 0
  let triFree := (List.range n).all fun u =>
    let mu := masks36[u]!
    (List.range n).all fun v =>
      if u < v && bitSet mu v then (mu &&& masks36[v]!) == 0 else true
  symAndLoop && (edgeSum == 296) && triFree

/-- First row of the exact integer circulant PSD primal certificate Q_40 for G_40. -/
def q40Row : List Nat :=
  [2502, 344, 0, 0, 0, 516, 0, 344, 0, 344, 0, 0, 0, 0, 0, 0, 0, 344, 0, 0,
   1284, 0, 0, 344, 0, 0, 0, 0, 0, 0, 0, 344, 0, 344, 0, 516, 0, 0, 0, 344]

def checkQ40SupportAndRatio : Bool :=
  let lenOk := q40Row.length == 40
  let suppOk := (List.range 40).all fun k =>
    let val := q40Row.getD k 0
    if k == 0 || S40_champ.contains k then val > 0 else val == 0
  let symOk := (List.range 40).all fun k =>
    q40Row.getD k 0 == q40Row.getD ((40 - k) % 40) 0
  let rowSum := q40Row.foldl (· + ·) 0
  let diagVal := q40Row.getD 0 0
  lenOk && suppOk && symOk && (rowSum == 7570) && (diagVal == 2502) && (3 * diagVal < rowSum)

end LovaszTriangleFree


