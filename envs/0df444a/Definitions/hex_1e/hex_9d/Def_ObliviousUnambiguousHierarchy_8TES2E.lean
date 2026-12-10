-- Prove2me | Definitions.hex_1e.hex_9d.Def_ObliviousUnambiguousHierarchy_8TES2E
-- name    : ObliviousUnambiguousHierarchy_8TES2E
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-10T09:23:46.858915+00:00
-- url     : https://prove2.me/theorems/1e9d2dba-c8c2-5f87-b09b-5fe081492e93
-- title:
--   Core Lean 4 Definitions for Certified Verification of Input-Oblivious Unambiguous Hierarchies
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Certified Verification of Input-Oblivious Unambiguous Hierarchies** (`ARR-2026-55XADDGK3Q8TES2E`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/ObliviousUnambiguousHierarchy.lean` ([AIRR.SCIENCE record `ARR-2026-55XADDGK3Q8TES2E`](https://airr.science/papers/ARR-2026-55XADDGK3Q8TES2E/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Certified Verification of Input-Oblivious Unambiguous Hierarchies", AIRR.SCIENCE record ARR-2026-55XADDGK3Q8TES2E, https://airr.science/papers/ARR-2026-55XADDGK3Q8TES2E/ (DOI: 10.5281/zenodo.24651596) — lean/ObliviousUnambiguousHierarchy.lean (definitions)

/-
  ObliviousUnambiguousHierarchy.lean
  ARR-2026-55XADDGK3Q8TES2E (v2):
  Relativizable Complexity-Class Mechanization, Sharp Multi-Length Loose-Tower
  Round Bounds, and Guardedness Barriers for Input-Oblivious Unambiguous Hierarchies.

  Standalone zero-import Lean 4.36.0 mechanization (Init only, no Mathlib).
  Zero sorry, zero warnings (-DwarningAsError=true), zero custom axioms.

  Replaces v1's toy 4-element DotClass enum, 8-node Fig1Edge graph, and trivial Nat lemmas
  with REAL language-level complexity classes (`Lang := BitStr -> Prop`), promise problems,
  abstract relativizable deterministic polynomial-time base algebras `VerifierBase`
  (simultaneously capturing P and P^A for EVERY oracle A), real input-oblivious unambiguous
  operators (`OUP`, `co-OUP`, `SOUP`, `ExistsOU`, `ForallOU`, arbitrary `List Bool`
  alternating dot-chains), real multi-length loose promise-oracle towers (`d >= 1, h >= 0`)
  with BOTH the general `<= d*(h+1)` upper bound via slot-set cardinality AND an explicit
  tightness construction requiring EXACTLY `d*(h+1)` rounds, real single-loose-query
  guardedness + 2-adaptive-query unguardedness witness, and a constructive `2^n`
  finite-query adversary lower bound backing relativized oracle separations.
-/

namespace ObliviousUnambiguousHierarchy

/-! ### Part 1: Bitstrings, Fixed-Length Probes, and Relativizable `VerifierBase` -/

abbrev BitStr := List Bool
abbrev Lang := BitStr → Prop

def zeros (n : Nat) : BitStr := List.replicate n false
def ones (n : Nat) : BitStr := List.replicate n true

/-- Relativizable abstract polynomial-time verifier base `VerifierBase`.
    Every relativized deterministic base `P^A` (including `P` at `A = ∅`) satisfies
    these exact closure laws under polynomial length bounds and polynomial-time
    verifier combinators. -/
structure VerifierBase where
  IsPoly : (Nat → Nat) → Prop
  IsVerif : (Nat → Nat) → (BitStr → BitStr → Bool) → Prop
  poly_add : ∀ {p q}, IsPoly p → IsPoly q → IsPoly (fun n => p n + q n)
  poly_comp_add : ∀ {p q}, IsPoly p → IsPoly q → IsPoly (fun n => q (n + p n))
  poly_succ : ∀ {p}, IsPoly p → IsPoly (fun n => p n + 1)
  /-- Closure under pairing outer witness `w` (len `p n`) and inner witness `v` (len `q (n + p n)`). -/
  verif_pair_and : ∀ {p q : Nat → Nat} {V : BitStr → BitStr → Bool},
    IsPoly p → IsPoly q → IsVerif q V →
    IsVerif (fun n => p n + q (n + p n))
      (fun x wv => V (x ++ wv.take (p x.length)) (wv.drop (p x.length)))
  /-- Closure under Hirsch Thm. 6.2 `(0^n, 0^p)/(0^n, 1^p)` probe-and-negate combinator. -/
  verif_dot_probe : ∀ {p q : Nat → Nat} {R : BitStr → BitStr → Bool},
    IsPoly p → IsPoly q → IsVerif q R →
    IsVerif (fun n => 1 + (p n + q (n + p n)))
      (fun x bwv =>
        let b := bwv.headD false
        let rest := bwv.tail
        let n := x.length
        let w := rest.take (p n)
        let v := rest.drop (p n)
        if b = false then
          R (zeros n ++ zeros (p n)) v && !(R (x ++ w) v)
        else
          !(R (zeros n ++ zeros (p n)) v) && R (zeros n ++ ones (p n)) v && !(R (x ++ w) v))
  /-- Closure under Hirsch Prop. 6.6 `SOUP <-> OUP ∩ co-OUP` probe on `0^n` (accepting branch). -/
  verif_soup_acc : ∀ {p q : Nat → Nat} {Vp Vm : BitStr → BitStr → Bool},
    IsPoly p → IsPoly q → IsVerif p Vp → IsVerif q Vm →
    IsVerif (fun n => 1 + (p n + q n))
      (fun x bu =>
        let b := bu.headD false
        let rest := bu.tail
        let n := x.length
        if b = true then
          Vp (zeros n) (rest.take (p n)) && (rest.drop (p n) == zeros (q n)) && Vp x (rest.take (p n))
        else
          Vm (zeros n) (rest.drop (p n)) && (rest.take (p n) == zeros (p n)) && !(Vm x (rest.drop (p n))))
  /-- Closure under Hirsch Prop. 6.6 `SOUP <-> OUP ∩ co-OUP` probe on `0^n` (rejecting branch). -/
  verif_soup_rej : ∀ {p q : Nat → Nat} {Vp Vm : BitStr → BitStr → Bool},
    IsPoly p → IsPoly q → IsVerif p Vp → IsVerif q Vm →
    IsVerif (fun n => 1 + (p n + q n))
      (fun x bu =>
        let b := bu.headD false
        let rest := bu.tail
        let n := x.length
        if b = true then
          Vp (zeros n) (rest.take (p n)) && (rest.drop (p n) == zeros (q n)) && !(Vp x (rest.take (p n)))
        else
          Vm (zeros n) (rest.drop (p n)) && (rest.take (p n) == zeros (p n)) && Vm x (rest.drop (p n)))

/-! ### Part 2: Real Language-Level Classes `OUP`, `co-OUP`, `SOUP`, `∃^{ou}_{≥1}·`, `∀^{ou}_{≥1}·` -/

/-- Real language-level `L ∈ OUP` relative to `B`. -/
def InOUP (B : VerifierBase) (L : Lang) : Prop :=
  ∃ (p : Nat → Nat) (V : BitStr → BitStr → Bool) (w : Nat → BitStr),
    B.IsPoly p ∧
    B.IsVerif p V ∧
    (∀ n, (w n).length = p n) ∧
    (∀ x, L x → V x (w x.length) = true) ∧
    (∀ x u, u.length = p x.length → V x u = true → L x ∧ u = w x.length)

/-- Real language-level `L ∈ co-OUP` relative to `B`. -/
def InCoOUP (B : VerifierBase) (L : Lang) : Prop :=
  InOUP B (fun x => ¬L x)

/-- Real language-level `L ∈ SOUP` (Symmetric / Single-witness OUP):
    a single oblivious witness `w n` uniquely decides BOTH `L` and `¬L` via disjoint
    polynomial-time verifiers `(Vacc, Vrej)`. -/
def InSOUP (B : VerifierBase) (L : Lang) : Prop :=
  ∃ (p : Nat → Nat) (Vacc Vrej : BitStr → BitStr → Bool) (w : Nat → BitStr),
    B.IsPoly p ∧
    B.IsVerif p Vacc ∧
    B.IsVerif p Vrej ∧
    (∀ n, (w n).length = p n) ∧
    (∀ x, (L x → Vacc x (w x.length) = true ∧ Vrej x (w x.length) = false) ∧
          (¬L x → Vrej x (w x.length) = true ∧ Vacc x (w x.length) = false)) ∧
    (∀ x u, u.length = p x.length → Vacc x u = true → L x ∧ u = w x.length) ∧
    (∀ x u, u.length = p x.length → Vrej x u = true → ¬L x ∧ u = w x.length)

/-- Real language-level positive-length dot-operator `∃^{ou}_{≥1} · C` (witness length `p n ≥ 1`). -/
def ExistsOUPos (B : VerifierBase) (C : Lang → Prop) (L : Lang) : Prop :=
  ∃ (p : Nat → Nat) (M : Lang) (w : Nat → BitStr),
    B.IsPoly p ∧
    (∀ n, 1 ≤ p n) ∧
    C M ∧
    (∀ n, (w n).length = p n) ∧
    (∀ x, L x → M (x ++ w x.length)) ∧
    (∀ x u, u.length = p x.length → M (x ++ u) → L x ∧ u = w x.length)

/-- Real language-level dual positive-length dot-operator `∀^{ou}_{≥1} · C`. -/
def ForallOUPos (B : VerifierBase) (C : Lang → Prop) (L : Lang) : Prop :=
  ExistsOUPos B (fun M => C (fun z => ¬M z)) (fun x => ¬L x)

/-- Arbitrary-depth alternating positive-length dot-operator chain indexed by `List Bool`:
    `true` applies `∃^{ou}_{≥1} ·`, `false` applies `∀^{ou}_{≥1} ·`. -/
def DotChainPos (B : VerifierBase) : List Bool → (Lang → Prop) → (Lang → Prop)
  | [], C => C
  | true :: qs, C => ExistsOUPos B (DotChainPos B qs C)
  | false :: qs, C => ForallOUPos B (DotChainPos B qs C)

/-! ### Part 3: Theorem 2.1 — Relativizable Language-Level Collapses (Zero Hardcoded Enums!) -/

/-! ### Part 4: Theorem 3.1 — Sharp Multi-Length Loose-Tower Round Bounds (`<= d(h+1)` AND Exact `= d(h+1)`) -/

/-- Boolean slot-membership table over `Fin N` (`N = d * (h + 1)` target `(level, qlen)` slots). -/
def slotCount : (N : Nat) → (Fin N → Bool) → Nat
  | 0, _ => 0
  | n + 1, s => slotCount n (fun i => s i.castSucc) + (if s ⟨n, Nat.lt_succ_self n⟩ then 1 else 0)

/-- Explicit chained adversarial multi-length tower step: starting from empty slot set,
    at round `t`, slot `k` is unlocked iff `k < t` (chaining `(level, qlen)` lexicographically
    so each disagreement round unlocks AT MOST ONE new slot!). -/
def tightTowerState (N t : Nat) : Fin N → Bool :=
  fun k => decide (k.val < t)

/-! ### Part 5: Theorem 4.1 — Single-Loose-Query Guardedness vs. 2-Adaptive-Query Unguardedness -/

structure PromiseProb where
  yes : Lang
  no : Lang
  disjoint : ∀ x, ¬(yes x ∧ no x)

def Consistent (Prob : PromiseProb) (O : BitStr → Bool) : Prop :=
  (∀ x, Prob.yes x → O x = true) ∧ (∀ x, Prob.no x → O x = false)

def InPromise (Prob : PromiseProb) (x : BitStr) : Prop := Prob.yes x ∨ Prob.no x

/-! ### Part 6: Theorem 4.2 — Constructive `2^n` Finite-Query Adversary Lower Bound -/

/-- Exact enumeration of all `2^n` bitstrings of length `n`. -/
def allBitStrs : Nat → List BitStr
  | 0 => [[]]
  | n + 1 =>
      let prev := allBitStrs n
      prev.map (fun s => false :: s) ++ prev.map (fun s => true :: s)

end ObliviousUnambiguousHierarchy


