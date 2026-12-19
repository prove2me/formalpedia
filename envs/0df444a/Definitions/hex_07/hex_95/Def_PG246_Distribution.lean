-- Prove2me | Definitions.hex_07.hex_95.Def_PG246_Distribution
-- name    : PG246_Distribution
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T20:42:49.882939+00:00
-- url     : https://prove2.me/theorems/0795aaa1-a6a4-543f-a130-6b30f8a6e751
-- title:
--   Prime counting and levels of distribution for the bounded-gap sieve
-- statement:
--   Count primes up to a real cutoff, optionally restricted to a set and a residue class. A level of distribution $\theta$ relative to $\Xi$ controls the sum of maximal discrepancies over moduli $q\le x^\theta$ coprime to $\Xi$ by $C_A x/(\log x)^A$ for every $A\ge1$. Bombieri–Vinogradov asks for this estimate for all primes at every $\theta<1/2$.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsTheory/NumberTheory/{PrimeCountingZMod,PrimeCountingSubset,LevelOfDistribution,BombieriVinogradov}.lean, with pi from PrimeNumberTheoremAnd.Defs. Combined for Prove2Me.

import Mathlib

/- PrimeGapsTheory.NumberTheory.PrimeCountingZMod -/
section
/- pi from PrimeNumberTheoremAnd.Defs, reduced to the needed declaration. -/
noncomputable def pi (x : ℝ) : ℝ := Nat.primeCounting ⌊x⌋₊
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/



/-!
# The Prime Counting Function in Arithmetic Progressions

This file develops the API for counting primes in a fixed congruence class. Given a real bound
`x`, a modulus `q : ℕ`, and a residue `a : ZMod q`, we count primes `≤ x` that are congruent
to `a` mod `q`.

## Main definitions

* `Nat.PrimeZMod n q a` — predicate "`n` is prime and `n ≡ a (mod q)`".
* `Nat.primesBelowZMod n q a` — `Finset` of primes `< n` lying in the class `a` mod `q`.
* `Nat.primesLEZMod n q a` — `Finset` of primes `≤ n` lying in the class `a` mod `q`;
  definitionally `Nat.primesBelowZMod (n + 1) q a`.
* `Real.primeCountingZMod x q a` — the number of primes at most `x` in the residue class `a`.

## Notation

* `π(x; q, a)` denotes `primeCountingZMod x q a`.
* `π(x)` denotes `primeCounting x`.

Both notations are scoped to the `Real` namespace.

## Main results

* `Real.primeCountingZMod_eq_nat_card` — the counting function as the cardinality of a subtype.
* `Real.primeCountingZMod_eq_card_finset_range` — the corresponding finite-range formula.
* `Real.primeCountingZMod_one_eq_primeCounting` — modulus one recovers `pi`.
-/


open Nat Finset

section PrimeZMod

/-- A natural number `n` is prime with respect to `a` modulo `q` if `n` is a prime number and is
congruent to `a` modulo `q`. -/
@[pp_nodot]
def Nat.PrimeZMod (n q : ℕ) (a : ZMod q) : Prop := n.Prime ∧ n = a

namespace Nat

instance instDecidablePredPrimeZMod (q : ℕ) (a : ZMod q) :
    DecidablePred (fun x ↦ PrimeZMod x q a) := fun _ ↦ instDecidableAnd

end Nat

end PrimeZMod

section PrimeSetsZMod

namespace Nat

variable {p k n q : ℕ} {a : ZMod q}

/-- `Nat.primesBelowZMod n q a` is the set of primes less than `n` that are congruent to `a`
modulo `q`, as a `Finset`. -/
def primesBelowZMod (n q : ℕ) (a : ZMod q) : Finset ℕ :=
  {p ∈ Finset.range n | p.PrimeZMod q a}

/-- `Nat.primesLEZMod n q a` is the set of primes less than or equal to `n` that are congruent
to `a` modulo `q`, as a `Finset`. -/
def primesLEZMod (n q : ℕ) (a : ZMod q) : Finset ℕ := Nat.primesBelowZMod (n + 1) q a

lemma primesBelowZMod_eq_filter_range :
    Nat.primesBelowZMod n q a = filter (·.PrimeZMod q a) (range n) := rfl

lemma primesLEZMod_eq_filter_range :
    Nat.primesLEZMod n q a = filter (·.PrimeZMod q a) (range (n + 1)) := rfl

@[simp]
lemma primesBelowZMod_zero : Nat.primesBelowZMod 0 q a = ∅ := rfl

@[simp]
lemma primesBelowZMod_one : Nat.primesBelowZMod 1 q a = ∅ := rfl

@[simp]
lemma primesBelowZMod_two : Nat.primesBelowZMod 2 q a = ∅ := rfl

@[simp]
lemma primesLEZMod_zero : Nat.primesLEZMod 0 q a = ∅ := primesBelowZMod_one

@[simp]
lemma primesLEZMod_one : Nat.primesLEZMod 1 q a = ∅ := primesBelowZMod_two

theorem primesBelowZMod_eq_primesLEZMod_sub_one (n : ℕ) :
    Nat.primesBelowZMod n q a = Nat.primesLEZMod (n - 1) q a := by
  cases n <;> simp [Nat.primesLEZMod]

lemma mem_primesBelowZMod : n ∈ Nat.primesBelowZMod k q a ↔ n < k ∧ n.PrimeZMod q a := by
  simp [Nat.primesBelowZMod]

lemma mem_primesLEZMod : p ∈ Nat.primesLEZMod n q a ↔ p ≤ n ∧ p.PrimeZMod q a := by
  simp [Nat.primesLEZMod, mem_primesBelowZMod]

lemma primeZMod_of_mem_primesBelowZMod (h : p ∈ Nat.primesBelowZMod n q a) :
    p.PrimeZMod q a := (mem_filter.mp h).2

lemma primeZMod_of_mem_primesLEZMod (hp : p ∈ Nat.primesLEZMod n q a) :
    p.PrimeZMod q a := primeZMod_of_mem_primesBelowZMod hp

lemma prime_of_mem_primesBelowZMod (h : p ∈ Nat.primesBelowZMod n q a) : p.Prime :=
  (primeZMod_of_mem_primesBelowZMod h).1

lemma prime_of_mem_primesLEZMod (hp : p ∈ Nat.primesLEZMod n q a) : p.Prime :=
  (primeZMod_of_mem_primesLEZMod hp).1

lemma lt_of_mem_primesBelowZMod (h : p ∈ Nat.primesBelowZMod n q a) : p < n :=
  mem_range.mp <| mem_of_mem_filter p h

lemma le_of_mem_primesLEZMod (hp : p ∈ Nat.primesLEZMod n q a) : p ≤ n := (mem_primesLEZMod.mp hp).1

lemma one_lt_of_mem_primesBelowZMod (hp : p ∈ Nat.primesBelowZMod n q a) : 1 < p :=
  (prime_of_mem_primesBelowZMod hp).one_lt

lemma one_lt_of_mem_primesLEZMod (hp : p ∈ Nat.primesLEZMod n q a) : 1 < p :=
  one_lt_of_mem_primesBelowZMod hp

lemma two_le_of_mem_primesBelowZMod (hp : p ∈ Nat.primesBelowZMod n q a) : 2 ≤ p :=
  (prime_of_mem_primesBelowZMod hp).two_le

lemma two_le_of_mem_primesLEZMod (hp : p ∈ Nat.primesLEZMod n q a) : 2 ≤ p :=
  two_le_of_mem_primesBelowZMod hp

/-- A filter over `range n` by a predicate holding only at `c` and above is a filter over
`Ico c n`. -/
lemma filter_range_eq_filter_Ico {P : ℕ → Prop} [DecidablePred P] {c : ℕ}
    (hc : ∀ p, P p → c ≤ p) : filter P (range n) = filter P (Ico c n) := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  exact ⟨fun ⟨hb, hP⟩ ↦ ⟨⟨hc p hP, hb⟩, hP⟩, fun ⟨⟨_, hb⟩, hP⟩ ↦ ⟨hb, hP⟩⟩

/-- A filter over `range (n + 1)` by a predicate holding only at `c` and above is a filter over
`Icc c n`. -/
lemma filter_range_succ_eq_filter_Icc {P : ℕ → Prop} [DecidablePred P] {c : ℕ}
    (hc : ∀ p, P p → c ≤ p) : filter P (range (n + 1)) = filter P (Icc c n) := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, Nat.lt_succ_iff]
  exact ⟨fun ⟨hb, hP⟩ ↦ ⟨⟨hc p hP, hb⟩, hP⟩, fun ⟨⟨_, hb⟩, hP⟩ ↦ ⟨hb, hP⟩⟩

lemma primesBelowZMod_eq_filter_Ico_zero :
    Nat.primesBelowZMod n q a = filter (·.PrimeZMod q a) (Ico 0 n) :=
  filter_range_eq_filter_Ico fun _ _ ↦ Nat.zero_le _

lemma primesLEZMod_eq_filter_Icc_zero :
    Nat.primesLEZMod n q a = filter (·.PrimeZMod q a) (Icc 0 n) :=
  filter_range_succ_eq_filter_Icc fun _ _ ↦ Nat.zero_le _

lemma primesBelowZMod_eq_filter_Ico_one :
    Nat.primesBelowZMod n q a = filter (·.PrimeZMod q a) (Ico 1 n) :=
  filter_range_eq_filter_Ico fun _ hP ↦ hP.1.one_le

lemma primesLEZMod_eq_filter_Icc_one :
    Nat.primesLEZMod n q a = filter (·.PrimeZMod q a) (Icc 1 n) :=
  filter_range_succ_eq_filter_Icc fun _ hP ↦ hP.1.one_le

lemma primesBelowZMod_eq_filter_Ico_two :
    Nat.primesBelowZMod n q a = filter (·.PrimeZMod q a) (Ico 2 n) :=
  filter_range_eq_filter_Ico fun _ hP ↦ hP.1.two_le

lemma primesLEZMod_eq_filter_Icc_two :
    Nat.primesLEZMod n q a = filter (·.PrimeZMod q a) (Icc 2 n) :=
  filter_range_succ_eq_filter_Icc fun _ hP ↦ hP.1.two_le

lemma primesBelowZMod_mono : Monotone (Nat.primesBelowZMod · q a) :=
  (monotone_filter_left _).comp range_mono

lemma primesLEZMod_mono : Monotone (Nat.primesLEZMod · q a) :=
  fun _ _ h ↦ primesBelowZMod_mono (Nat.succ_le_succ h)

lemma primesBelowZMod_succ : Nat.primesBelowZMod (n + 1) q a =
    if n.PrimeZMod q a then insert n (Nat.primesBelowZMod n q a)
    else Nat.primesBelowZMod n q a := by
  rw [Nat.primesBelowZMod, Nat.primesBelowZMod, Finset.range_add_one, Finset.filter_insert]

lemma primesLEZMod_succ : Nat.primesLEZMod (n + 1) q a =
    if (n + 1).PrimeZMod q a then insert (n + 1) (Nat.primesLEZMod n q a)
    else Nat.primesLEZMod n q a :=
  primesBelowZMod_succ

lemma notMem_primesBelowZMod (n : ℕ) : n ∉ Nat.primesBelowZMod n q a :=
  fun hn ↦ (lt_of_mem_primesBelowZMod hn).false

lemma notMem_primesLEZMod (n : ℕ) : n + 1 ∉ Nat.primesLEZMod n q a := notMem_primesBelowZMod (n + 1)

lemma primesLEZMod_eq_primesBelowZMod_insert_iff :
    n.primesLEZMod q a = insert n (n.primesBelowZMod q a) ↔ n.PrimeZMod q a := by
  grind [Nat.primesLEZMod, primesBelowZMod_succ, notMem_primesBelowZMod]

end Nat

end PrimeSetsZMod

section PrimeCountingZMod

namespace Real

/-- The number of primes at most `x` in the residue class `a` modulo `q`. -/
noncomputable def primeCountingZMod (x : ℝ) (q : ℕ) (a : ZMod q) : ℕ :=
  {p : ℕ | p.Prime ∧ (p : ZMod q) = a ∧ p ≤ x}.ncard

/-- Write `π(x; q, a)` for `Real.primeCountingZMod x q a`. -/
scoped[Real] notation "π(" x "; " q ", " a ")" => Real.primeCountingZMod x q a

/-- Write `π(x)` for the prime-counting function `pi x`. -/
scoped[Real] notation "π(" x ")" => pi x

lemma primeCountingZMod_def (x : ℝ) (q : ℕ) (a : ZMod q) :
    π(x; q, a) = {p : ℕ | p.Prime ∧ (p : ZMod q) = a ∧ p ≤ x}.ncard := rfl

lemma primeCountingZMod_setFinite (x : ℝ) (q : ℕ) (a : ZMod q) :
    ({p : ℕ | p.Prime ∧ (p : ZMod q) = a ∧ p ≤ x} : Set ℕ).Finite :=
  (Set.finite_Iic ⌊x⌋₊).subset fun _ hp ↦ (Nat.le_floor_iff' hp.1.ne_zero).2 hp.2.2

lemma primeCountingZMod_eq_nat_card (x : ℝ) (q : ℕ) (a : ZMod q) :
    π(x; q, a) = Nat.card {p : ℕ // p.Prime ∧ (p : ZMod q) = a ∧ p ≤ x} := rfl

lemma primeCountingZMod_eq_card_finset_range (x : ℝ) (q : ℕ) (a : ZMod q) :
    π(x; q, a) = #{p ∈ Finset.range (⌊x⌋₊ + 1) | (p : ℕ).Prime ∧ (p : ZMod q) = a} := by
  rw [primeCountingZMod_def, ← Set.ncard_coe_finset]
  congr 1
  ext p
  grind [Nat.le_floor_iff', Nat.Prime.ne_zero]

@[simp]
lemma primeCountingZMod_one_eq_primeCounting {x : ℝ} {a : ZMod 1} : π(x; 1, a) = π(x) := by
  rw [primeCountingZMod_eq_card_finset_range]
  simp [_root_.pi, primeCounting, primeCounting', count_eq_card_filter_range,
    Subsingleton.elim (α := ZMod 1) _ 0]

end Real

end PrimeCountingZMod
end

/- PrimeGapsTheory.NumberTheory.PrimeCountingSubset -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/



/-!
# The Prime Counting Function in Arithmetic Progressions, restricted to a Subset

This file extends `PrimeGapsTheory.NumberTheory.PrimeCountingZMod` by restricting prime counts
to a fixed subset `S : Set ℕ`.

The natural-number API consists of predicates and finite sets used to describe the counted primes.
The counting functions themselves take real bounds and are defined directly with `Set.ncard`, so
they apply to arbitrary subsets without a decidable-membership hypothesis.

## Main definitions

* `Nat.PrimeWithin n S` — predicate “`n` is prime and `n ∈ S`”.
* `Nat.PrimeZModWithin n q a S` — the same predicate with the congruence `n ≡ a (mod q)`.
* `Nat.primesBelowWithin`, `Nat.primesLEWithin` — finite sets of primes in `S`.
* `Nat.primesBelowZModWithin`, `Nat.primesLEZModWithin` — their congruence-restricted
  analogues.
* `Real.primeCountingWithin x S` — the number of primes at most `x` in `S`.
* `Real.primeCountingZModWithin x q a S` — the number also congruent to `a` modulo `q`.

The notations `π[S](x)` and `π[S](x; q, a)` are scoped to the `Real` namespace.

## Main results

* `Real.primeCountingWithin_eq_nat_card` and
  `Real.primeCountingZModWithin_eq_nat_card` express the counts as subtype cardinalities.
* `Real.primeCountingWithin_eq_card_finset_range` and
  `Real.primeCountingZModWithin_eq_card_finset_range` give finite-range formulas.
* The `…_univ`, `…_inter_setOf_prime`, and `…_setOf_prime` lemmas relate restricted
  counting to unrestricted counting.
* `Real.primeCountingZModWithin_one_eq_primeCountingWithin` removes the vacuous
  modulus-one condition.
-/


open Nat Finset

/-- A natural number `n` is prime *with respect to a subset* `S` if `n` is prime and
`n` lies in `S`. -/
@[pp_nodot]
def Nat.PrimeWithin (n : ℕ) (S : Set ℕ) : Prop := n.Prime ∧ n ∈ S

/-- A natural number `n` is prime *with respect to* `S` *and to the residue class* `a`
*modulo* `q` if `n` is prime, congruent to `a` modulo `q`, and lies in `S`. -/
@[pp_nodot]
def Nat.PrimeZModWithin (n q : ℕ) (a : ZMod q) (S : Set ℕ) : Prop := n.PrimeZMod q a ∧ n ∈ S

namespace Nat

instance instDecidablePredPrimeWithin (S : Set ℕ) [DecidablePred (· ∈ S)] :
    DecidablePred (fun x ↦ PrimeWithin x S) := fun _ ↦ instDecidableAnd

instance instDecidablePredPrimeZModWithin (q : ℕ) (a : ZMod q) (S : Set ℕ)
    [DecidablePred (· ∈ S)] : DecidablePred (fun x ↦ PrimeZModWithin x q a S) :=
  fun _ ↦ instDecidableAnd

lemma primeZModWithin_iff (n q : ℕ) (a : ZMod q) (S : Set ℕ) :
    n.PrimeZModWithin q a S ↔ n.Prime ∧ (n : ZMod q) = a ∧ n ∈ S := and_assoc

variable {p k n q : ℕ} {a : ZMod q} {S : Set ℕ}

/-- `Nat.primesBelowWithin n S` is the set of primes less than `n` that lie in `S`,
as a `Finset`. -/
def primesBelowWithin (n : ℕ) (S : Set ℕ) [DecidablePred (· ∈ S)] : Finset ℕ :=
  {p ∈ Finset.range n | p.PrimeWithin S}

/-- `Nat.primesLEWithin n S` is the set of primes less than or equal to `n` that lie
in `S`, as a `Finset`. -/
def primesLEWithin (n : ℕ) (S : Set ℕ) [DecidablePred (· ∈ S)] : Finset ℕ :=
  Nat.primesBelowWithin (n + 1) S

/-- `Nat.primesBelowZModWithin n q a S` is the set of primes less than `n` that lie
in `S` and are congruent to `a` modulo `q`, as a `Finset`. -/
def primesBelowZModWithin (n q : ℕ) (a : ZMod q) (S : Set ℕ)
    [DecidablePred (· ∈ S)] : Finset ℕ :=
  {p ∈ Finset.range n | p.PrimeZModWithin q a S}

/-- `Nat.primesLEZModWithin n q a S` is the set of primes less than or equal to `n`
that lie in `S` and are congruent to `a` modulo `q`, as a `Finset`. -/
def primesLEZModWithin (n q : ℕ) (a : ZMod q) (S : Set ℕ)
    [DecidablePred (· ∈ S)] : Finset ℕ :=
  Nat.primesBelowZModWithin (n + 1) q a S

variable [DecidablePred (· ∈ S)]

lemma primesBelowWithin_eq_filter_range :
    Nat.primesBelowWithin n S = filter (·.PrimeWithin S) (range n) := rfl

lemma primesLEWithin_eq_filter_range :
    Nat.primesLEWithin n S = filter (·.PrimeWithin S) (range (n + 1)) := rfl

lemma primesBelowZModWithin_eq_filter_range :
    Nat.primesBelowZModWithin n q a S = filter (·.PrimeZModWithin q a S) (range n) := rfl

lemma primesLEZModWithin_eq_filter_range :
    Nat.primesLEZModWithin n q a S = filter (·.PrimeZModWithin q a S) (range (n + 1)) := rfl

@[simp]
lemma primesBelowWithin_zero : Nat.primesBelowWithin 0 S = ∅ := rfl

@[simp]
lemma primesBelowWithin_one : Nat.primesBelowWithin 1 S = ∅ := rfl

@[simp]
lemma primesBelowWithin_two : Nat.primesBelowWithin 2 S = ∅ := rfl

@[simp]
lemma primesLEWithin_zero : Nat.primesLEWithin 0 S = ∅ := primesBelowWithin_one

@[simp]
lemma primesLEWithin_one : Nat.primesLEWithin 1 S = ∅ := primesBelowWithin_two

@[simp]
lemma primesBelowZModWithin_zero : Nat.primesBelowZModWithin 0 q a S = ∅ := rfl

@[simp]
lemma primesBelowZModWithin_one : Nat.primesBelowZModWithin 1 q a S = ∅ := rfl

@[simp]
lemma primesBelowZModWithin_two : Nat.primesBelowZModWithin 2 q a S = ∅ := rfl

@[simp]
lemma primesLEZModWithin_zero : Nat.primesLEZModWithin 0 q a S = ∅ := primesBelowZModWithin_one

@[simp]
lemma primesLEZModWithin_one : Nat.primesLEZModWithin 1 q a S = ∅ := primesBelowZModWithin_two

theorem primesBelowWithin_eq_primesLEWithin_sub_one (n : ℕ) :
    Nat.primesBelowWithin n S = Nat.primesLEWithin (n - 1) S := by
  cases n <;> simp [primesLEWithin]

theorem primesBelowZModWithin_eq_primesLEZModWithin_sub_one (n : ℕ) :
    Nat.primesBelowZModWithin n q a S = Nat.primesLEZModWithin (n - 1) q a S := by
  cases n <;> simp [primesLEZModWithin]

lemma mem_primesBelowWithin : n ∈ Nat.primesBelowWithin k S ↔ n < k ∧ n.PrimeWithin S := by
  simp [primesBelowWithin]

lemma mem_primesLEWithin : p ∈ Nat.primesLEWithin n S ↔ p ≤ n ∧ p.PrimeWithin S := by
  simp [primesLEWithin, mem_primesBelowWithin]

lemma mem_primesBelowZModWithin :
    n ∈ Nat.primesBelowZModWithin k q a S ↔ n < k ∧ n.PrimeZModWithin q a S := by
  simp [primesBelowZModWithin]

lemma mem_primesLEZModWithin :
    p ∈ Nat.primesLEZModWithin n q a S ↔ p ≤ n ∧ p.PrimeZModWithin q a S := by
  simp [primesLEZModWithin, mem_primesBelowZModWithin]

lemma primeWithin_of_mem_primesBelowWithin (h : p ∈ Nat.primesBelowWithin n S) :
    p.PrimeWithin S := (mem_filter.mp h).2

lemma primeWithin_of_mem_primesLEWithin (hp : p ∈ Nat.primesLEWithin n S) :
    p.PrimeWithin S := primeWithin_of_mem_primesBelowWithin hp

lemma prime_of_mem_primesBelowWithin (h : p ∈ Nat.primesBelowWithin n S) : p.Prime :=
  (primeWithin_of_mem_primesBelowWithin h).1

lemma prime_of_mem_primesLEWithin (hp : p ∈ Nat.primesLEWithin n S) : p.Prime :=
  (primeWithin_of_mem_primesLEWithin hp).1

lemma mem_within_of_mem_primesBelowWithin (h : p ∈ Nat.primesBelowWithin n S) : p ∈ S :=
  (primeWithin_of_mem_primesBelowWithin h).2

lemma mem_within_of_mem_primesLEWithin (hp : p ∈ Nat.primesLEWithin n S) : p ∈ S :=
  (primeWithin_of_mem_primesLEWithin hp).2

lemma primeZModWithin_of_mem_primesBelowZModWithin (h : p ∈ Nat.primesBelowZModWithin n q a S) :
    p.PrimeZModWithin q a S := (mem_filter.mp h).2

lemma primeZModWithin_of_mem_primesLEZModWithin (hp : p ∈ Nat.primesLEZModWithin n q a S) :
    p.PrimeZModWithin q a S := primeZModWithin_of_mem_primesBelowZModWithin hp

lemma primeZMod_of_mem_primesBelowZModWithin
    (h : p ∈ Nat.primesBelowZModWithin n q a S) : p.PrimeZMod q a :=
  (primeZModWithin_of_mem_primesBelowZModWithin h).1

lemma primeZMod_of_mem_primesLEZModWithin
    (hp : p ∈ Nat.primesLEZModWithin n q a S) : p.PrimeZMod q a :=
  (primeZModWithin_of_mem_primesLEZModWithin hp).1

lemma prime_of_mem_primesBelowZModWithin (h : p ∈ Nat.primesBelowZModWithin n q a S) : p.Prime :=
  (primeZMod_of_mem_primesBelowZModWithin h).1

lemma prime_of_mem_primesLEZModWithin (hp : p ∈ Nat.primesLEZModWithin n q a S) : p.Prime :=
  (primeZMod_of_mem_primesLEZModWithin hp).1

lemma mem_within_of_mem_primesBelowZModWithin (h : p ∈ Nat.primesBelowZModWithin n q a S) : p ∈ S :=
  (primeZModWithin_of_mem_primesBelowZModWithin h).2

lemma mem_within_of_mem_primesLEZModWithin (hp : p ∈ Nat.primesLEZModWithin n q a S) : p ∈ S :=
  (primeZModWithin_of_mem_primesLEZModWithin hp).2

lemma lt_of_mem_primesBelowWithin (h : p ∈ Nat.primesBelowWithin n S) : p < n :=
  mem_range.mp <| mem_of_mem_filter p h

lemma le_of_mem_primesLEWithin (hp : p ∈ Nat.primesLEWithin n S) : p ≤ n :=
  (mem_primesLEWithin.mp hp).1

lemma lt_of_mem_primesBelowZModWithin (h : p ∈ Nat.primesBelowZModWithin n q a S) : p < n :=
  mem_range.mp <| mem_of_mem_filter p h

lemma le_of_mem_primesLEZModWithin (hp : p ∈ Nat.primesLEZModWithin n q a S) : p ≤ n :=
  (mem_primesLEZModWithin.mp hp).1

lemma one_lt_of_mem_primesBelowWithin (hp : p ∈ Nat.primesBelowWithin n S) : 1 < p :=
  (prime_of_mem_primesBelowWithin hp).one_lt

lemma one_lt_of_mem_primesLEWithin (hp : p ∈ Nat.primesLEWithin n S) : 1 < p :=
  one_lt_of_mem_primesBelowWithin hp

lemma two_le_of_mem_primesBelowWithin (hp : p ∈ Nat.primesBelowWithin n S) : 2 ≤ p :=
  (prime_of_mem_primesBelowWithin hp).two_le

lemma two_le_of_mem_primesLEWithin (hp : p ∈ Nat.primesLEWithin n S) : 2 ≤ p :=
  two_le_of_mem_primesBelowWithin hp

lemma one_lt_of_mem_primesBelowZModWithin (hp : p ∈ Nat.primesBelowZModWithin n q a S) : 1 < p :=
  (prime_of_mem_primesBelowZModWithin hp).one_lt

lemma one_lt_of_mem_primesLEZModWithin (hp : p ∈ Nat.primesLEZModWithin n q a S) : 1 < p :=
  one_lt_of_mem_primesBelowZModWithin hp

lemma two_le_of_mem_primesBelowZModWithin (hp : p ∈ Nat.primesBelowZModWithin n q a S) : 2 ≤ p :=
  (prime_of_mem_primesBelowZModWithin hp).two_le

lemma two_le_of_mem_primesLEZModWithin (hp : p ∈ Nat.primesLEZModWithin n q a S) : 2 ≤ p :=
  two_le_of_mem_primesBelowZModWithin hp

lemma primesBelowWithin_eq_filter_Ico_zero :
    Nat.primesBelowWithin n S = filter (·.PrimeWithin S) (Ico 0 n) :=
  filter_range_eq_filter_Ico fun _ _ ↦ Nat.zero_le _

lemma primesLEWithin_eq_filter_Icc_zero :
    Nat.primesLEWithin n S = filter (·.PrimeWithin S) (Icc 0 n) :=
  filter_range_succ_eq_filter_Icc fun _ _ ↦ Nat.zero_le _

lemma primesBelowWithin_eq_filter_Ico_one :
    Nat.primesBelowWithin n S = filter (·.PrimeWithin S) (Ico 1 n) :=
  filter_range_eq_filter_Ico fun _ hP ↦ hP.1.one_le

lemma primesLEWithin_eq_filter_Icc_one :
    Nat.primesLEWithin n S = filter (·.PrimeWithin S) (Icc 1 n) :=
  filter_range_succ_eq_filter_Icc fun _ hP ↦ hP.1.one_le

lemma primesBelowWithin_eq_filter_Ico_two :
    Nat.primesBelowWithin n S = filter (·.PrimeWithin S) (Ico 2 n) :=
  filter_range_eq_filter_Ico fun _ hP ↦ hP.1.two_le

lemma primesLEWithin_eq_filter_Icc_two :
    Nat.primesLEWithin n S = filter (·.PrimeWithin S) (Icc 2 n) :=
  filter_range_succ_eq_filter_Icc fun _ hP ↦ hP.1.two_le

lemma primesBelowZModWithin_eq_filter_Ico_zero :
    Nat.primesBelowZModWithin n q a S = filter (·.PrimeZModWithin q a S) (Ico 0 n) :=
  filter_range_eq_filter_Ico fun _ _ ↦ Nat.zero_le _

lemma primesLEZModWithin_eq_filter_Icc_zero :
    Nat.primesLEZModWithin n q a S = filter (·.PrimeZModWithin q a S) (Icc 0 n) :=
  filter_range_succ_eq_filter_Icc fun _ _ ↦ Nat.zero_le _

lemma primesBelowZModWithin_eq_filter_Ico_one :
    Nat.primesBelowZModWithin n q a S = filter (·.PrimeZModWithin q a S) (Ico 1 n) :=
  filter_range_eq_filter_Ico fun _ hP ↦ hP.1.1.one_le

lemma primesLEZModWithin_eq_filter_Icc_one :
    Nat.primesLEZModWithin n q a S = filter (·.PrimeZModWithin q a S) (Icc 1 n) :=
  filter_range_succ_eq_filter_Icc fun _ hP ↦ hP.1.1.one_le

lemma primesBelowZModWithin_eq_filter_Ico_two :
    Nat.primesBelowZModWithin n q a S = filter (·.PrimeZModWithin q a S) (Ico 2 n) :=
  filter_range_eq_filter_Ico fun _ hP ↦ hP.1.1.two_le

lemma primesLEZModWithin_eq_filter_Icc_two :
    Nat.primesLEZModWithin n q a S = filter (·.PrimeZModWithin q a S) (Icc 2 n) :=
  filter_range_succ_eq_filter_Icc fun _ hP ↦ hP.1.1.two_le

lemma primesBelowWithin_mono : Monotone (Nat.primesBelowWithin · S) :=
  (monotone_filter_left _).comp range_mono

lemma primesLEWithin_mono : Monotone (Nat.primesLEWithin · S) :=
  fun _ _ h ↦ primesBelowWithin_mono (Nat.succ_le_succ h)

lemma primesBelowZModWithin_mono : Monotone (Nat.primesBelowZModWithin · q a S) :=
  (monotone_filter_left _).comp range_mono

lemma primesLEZModWithin_mono : Monotone (Nat.primesLEZModWithin · q a S) :=
  fun _ _ h ↦ primesBelowZModWithin_mono (Nat.succ_le_succ h)

lemma primesBelowWithin_succ : Nat.primesBelowWithin (n + 1) S =
    if n.PrimeWithin S then insert n (Nat.primesBelowWithin n S)
    else Nat.primesBelowWithin n S := by
  simp [primesBelowWithin_eq_filter_range, range_add_one, filter_insert]

lemma primesLEWithin_succ : Nat.primesLEWithin (n + 1) S =
    if (n + 1).PrimeWithin S then insert (n + 1) (Nat.primesLEWithin n S)
    else Nat.primesLEWithin n S :=
  primesBelowWithin_succ

lemma primesBelowZModWithin_succ : Nat.primesBelowZModWithin (n + 1) q a S =
    if n.PrimeZModWithin q a S then insert n (Nat.primesBelowZModWithin n q a S)
    else Nat.primesBelowZModWithin n q a S := by
  simp [primesBelowZModWithin_eq_filter_range, range_add_one, filter_insert]

lemma primesLEZModWithin_succ : Nat.primesLEZModWithin (n + 1) q a S =
    if (n + 1).PrimeZModWithin q a S then insert (n + 1) (Nat.primesLEZModWithin n q a S)
    else Nat.primesLEZModWithin n q a S :=
  primesBelowZModWithin_succ

lemma notMem_primesBelowWithin (n : ℕ) : n ∉ Nat.primesBelowWithin n S :=
  fun hn ↦ (lt_of_mem_primesBelowWithin hn).false

lemma notMem_primesLEWithin (n : ℕ) : n + 1 ∉ Nat.primesLEWithin n S :=
  notMem_primesBelowWithin (n + 1)

lemma notMem_primesBelowZModWithin (n : ℕ) : n ∉ Nat.primesBelowZModWithin n q a S :=
  fun hn ↦ (lt_of_mem_primesBelowZModWithin hn).false

lemma notMem_primesLEZModWithin (n : ℕ) : n + 1 ∉ Nat.primesLEZModWithin n q a S :=
  notMem_primesBelowZModWithin (n + 1)

lemma primesLEWithin_eq_primesBelowWithin_insert_iff :
    n.primesLEWithin S = insert n (n.primesBelowWithin S) ↔ n.PrimeWithin S := by
  grind [Nat.primesLEWithin, primesBelowWithin_succ, notMem_primesBelowWithin]

lemma primesLEZModWithin_eq_primesBelowZModWithin_insert_iff :
    n.primesLEZModWithin q a S = insert n (n.primesBelowZModWithin q a S) ↔
      n.PrimeZModWithin q a S := by
  grind [Nat.primesLEZModWithin, primesBelowZModWithin_succ, notMem_primesBelowZModWithin]

end Nat

namespace Real

section

variable (x : ℝ) (q : ℕ) (a : ZMod q) (S : Set ℕ)

/-- The number of primes at most `x` lying in `S`. -/
noncomputable def primeCountingWithin : ℕ :=
  {p : ℕ | p.Prime ∧ p ∈ S ∧ p ≤ x}.ncard

/-- The number of primes at most `x` lying in `S` and in the residue class `a`
modulo `q`. -/
noncomputable def primeCountingZModWithin : ℕ :=
  {p : ℕ | p.Prime ∧ (p : ZMod q) = a ∧ p ∈ S ∧ p ≤ x}.ncard

/-- Write `π[S](x; q, a)` for `Real.primeCountingZModWithin x q a S`. -/
scoped[Real] notation "π[" S "](" x "; " q ", " a ")" =>
  Real.primeCountingZModWithin x q a S

/-- Write `π[S](x)` for `Real.primeCountingWithin x S`. -/
scoped[Real] notation "π[" S "](" x ")" => Real.primeCountingWithin x S

lemma primeCountingWithin_def : π[S](x) = {p : ℕ | p.Prime ∧ p ∈ S ∧ p ≤ x}.ncard := rfl

lemma primeCountingZModWithin_def :
    π[S](x; q, a) =
      {p : ℕ | p.Prime ∧ (p : ZMod q) = a ∧ p ∈ S ∧ p ≤ x}.ncard := rfl

lemma primeCountingWithin_set_finite : ({p : ℕ | p.Prime ∧ p ∈ S ∧ p ≤ x} : Set ℕ).Finite :=
  (Set.finite_Iic ⌊x⌋₊).subset fun _ ⟨_, _, hpx⟩ ↦ Nat.le_floor hpx

lemma primeCountingZModWithin_set_finite :
    ({p : ℕ | p.Prime ∧ (p : ZMod q) = a ∧ p ∈ S ∧ p ≤ x} : Set ℕ).Finite :=
  (Set.finite_Iic ⌊x⌋₊).subset fun _ ⟨_, _, _, hpx⟩ ↦ Nat.le_floor hpx

lemma primeCountingWithin_eq_nat_card : π[S](x) = Nat.card {p : ℕ // p.Prime ∧ p ∈ S ∧ p ≤ x} := rfl

lemma primeCountingZModWithin_eq_nat_card :
    π[S](x; q, a) = Nat.card {p : ℕ // p.Prime ∧ (p : ZMod q) = a ∧ p ∈ S ∧ p ≤ x} := rfl

variable [DecidablePred (· ∈ S)]

lemma primeCountingWithin_eq_card_finset_range :
    π[S](x) = #{p ∈ Finset.range (⌊x⌋₊ + 1) | (p : ℕ).Prime ∧ p ∈ S} := by
  rw [primeCountingWithin_def, ← Set.ncard_coe_finset]
  congr 1
  ext p
  grind [Nat.le_floor_iff', Nat.Prime.ne_zero]

lemma primeCountingZModWithin_eq_card_finset_range :
    π[S](x; q, a) =
      #{p ∈ Finset.range (⌊x⌋₊ + 1) | ((p : ℕ).Prime ∧ (p : ZMod q) = a) ∧ p ∈ S} := by
  rw [primeCountingZModWithin_def, ← Set.ncard_coe_finset]
  congr 1
  ext p
  grind [Nat.le_floor_iff', Nat.Prime.ne_zero]

lemma primeCountingWithin_eq_card_primesLEWithin : π[S](x) = #(⌊x⌋₊.primesLEWithin S) := by
  rw [primesLEWithin_eq_filter_range]
  exact primeCountingWithin_eq_card_finset_range x S

lemma primeCountingZModWithin_eq_card_primesLEZModWithin :
    π[S](x; q, a) = #(⌊x⌋₊.primesLEZModWithin q a S) := by
  rw [primesLEZModWithin_eq_filter_range]
  exact primeCountingZModWithin_eq_card_finset_range x q a S

end

@[simp]
lemma primeCountingZModWithin_univ (x : ℝ) (q : ℕ) (a : ZMod q) :
    π[Set.univ](x; q, a) = π(x; q, a) := by
  simp [Real.primeCountingZModWithin, Real.primeCountingZMod]

@[simp]
lemma primeCountingZModWithin_one_eq_primeCountingWithin {x : ℝ} {a : ZMod 1} {S : Set ℕ} :
    π[S](x; 1, a) = π[S](x) := by
  simp [Real.primeCountingWithin, Real.primeCountingZModWithin, eq_iff_true_of_subsingleton]

@[simp]
lemma primeCountingWithin_univ (x : ℝ) : π[Set.univ](x) = π(x) := by
  rw [← primeCountingZModWithin_one_eq_primeCountingWithin
    (x := x) (a := (0 : ZMod 1)) (S := Set.univ),
    primeCountingZModWithin_univ, primeCountingZMod_one_eq_primeCounting]

@[simp]
lemma primeCountingWithin_inter_setOf_prime (x : ℝ) (S : Set ℕ) :
    π[S ∩ {p | p.Prime}](x) = π[S](x) := by
  grind [Real.primeCountingWithin]

@[simp]
lemma primeCountingZModWithin_inter_setOf_prime (x : ℝ) (q : ℕ) (a : ZMod q) (S : Set ℕ) :
    π[S ∩ {p | p.Prime}](x; q, a) = π[S](x; q, a) := by
  grind [Real.primeCountingZModWithin]

@[simp]
lemma primeCountingWithin_setOf_prime (x : ℝ) : π[{p | p.Prime}](x) = π(x) := by
  rw [← Set.univ_inter ({p | p.Prime} : Set ℕ), primeCountingWithin_inter_setOf_prime,
    primeCountingWithin_univ]

@[simp]
lemma primeCountingZModWithin_setOf_prime (x : ℝ) (q : ℕ) (a : ZMod q) :
    π[{p | p.Prime}](x; q, a) = π(x; q, a) := by
  rw [← Set.univ_inter ({p | p.Prime} : Set ℕ),
    primeCountingZModWithin_inter_setOf_prime, primeCountingZModWithin_univ]

end Real
end

/- PrimeGapsTheory.NumberTheory.LevelOfDistribution -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/





/-! # Level of distribution

The level of distribution of a set of natural numbers: a measure of how far one can push
equidistribution of the set over residue classes on average over the modulus.

## Main definitions

* `Nat.HasLevelOfDistribution`: the set `S` has level of distribution `θ` relative to `Ξ`.

## Implementation notes

The level of distribution is usually defined for a set of primes. Since it makes no difference
whether one considers the set of primes or its intersection with a set `S`, we define it for an
arbitrary `S` instead; `hasLevelOfDistribution_inter_Prime` records that the two agree.
-/


open Real

namespace Nat

/-- A set `S` of natural numbers has level of distribution `θ : ℝ` with respect to `Ξ : ℕ` if for
all `A > 1`, there is some constant `c > 0` such that for all `x ≥ 3`,
$$\sum_{\substack{q \leq x^{\theta} \\ (q, Ξ) = 1}} \max_{(q, a) = 1}
\left\lvert \pi_S(x; q, a) - \frac{\pi_S(X)}{\varphi(q)} \right\rvert ≤ C A \frac{X}{\log(X)}$$. -/
def HasLevelOfDistribution (S : Set ℕ) (θ : ℝ) (Ξ : ℕ) : Prop :=
  ∀ A ≥ (1 : ℝ), ∃ c > (0 : ℝ), ∀ x ≥ (3 : ℝ),
    ∑ q ∈ Finset.Icc (1 : ℕ) ⌊x ^ θ⌋₊ with Nat.gcd q Ξ = 1,
      ⨆ a : (ZMod q)ˣ, |(π[S](x; q, a) : ℝ) - (π[S](x) : ℝ) / q.totient| ≤ c * x / (Real.log x) ^ A

lemma hasLevelOfDistribution_def (S : Set ℕ) (θ : ℝ) (Ξ : ℕ) : HasLevelOfDistribution S θ Ξ ↔
    ∀ A ≥ (1 : ℝ), ∃ c > (0 : ℝ), ∀ x ≥ (3 : ℝ),
      ∑ q ∈ Finset.Icc (1 : ℕ) ⌊x ^ θ⌋₊ with Nat.gcd q Ξ = 1,
        ⨆ a : (ZMod q)ˣ, |(π[S](x; q, a) : ℝ) - (π[S](x) : ℝ) / q.totient| ≤
        c * x / (Real.log x) ^ A := Iff.rfl

lemma hasLevelOfDistribution_inter_Prime {S : Set ℕ} {θ : ℝ} {Ξ : ℕ} :
    HasLevelOfDistribution (S ∩ Prime) θ Ξ ↔ HasLevelOfDistribution S θ Ξ := by
  rw [show (S ∩ Prime : Set ℕ) = S ∩ {p | p.Prime} from rfl]
  simp only [hasLevelOfDistribution_def, Real.primeCountingZModWithin_inter_setOf_prime,
    Real.primeCountingWithin_inter_setOf_prime]

lemma hasLevelOfDistribution_zero {S : Set ℕ} {Ξ : ℕ} : HasLevelOfDistribution S 0 Ξ := by
  simp only [hasLevelOfDistribution_def, Real.rpow_zero, floor_one, Finset.Icc_self]
  intro _ _
  refine ⟨1, by positivity, fun x _ ↦ ?_⟩
  calc _
      = ∑ q ∈ {1}, ⨆ a : (ZMod q)ˣ, |(π[S](x; q, a) : ℝ) - π[S](x) / (φ q)| := by
        congr
        simp
    _ = ⨆ a : (ZMod 1)ˣ, |(π[S](x; 1, a) : ℝ) - π[S](x) / (φ 1)| := Finset.sum_singleton _ _
    _ = 0 := by simp
    _ ≤ _ := div_nonneg (by positivity) (by positivity [log_nonneg (x := x) <| by linarith])

lemma hasLevelOfDistribution_of_le {S : Set ℕ} {ϑ : ℝ} {Ξ : ℕ}
    (hlevel : HasLevelOfDistribution S ϑ Ξ) {θ : ℝ} (hθ : θ ≤ ϑ) :
    HasLevelOfDistribution S θ Ξ := by
  rw [hasLevelOfDistribution_def]
  intro A hA
  obtain ⟨c, hc₁, hc₂⟩ := hlevel A hA
  refine ⟨c, hc₁, fun x hx ↦ ?_⟩
  have h_le_pow_vartheta : x ^ θ ≤ x ^ ϑ :=
    (Real.strictMono_rpow_of_base_gt_one (b := x) (by linarith)).monotone hθ
  calc _
      ≤ ∑ q ∈ Finset.Icc 1 ⌊x ^ ϑ⌋₊ with q.gcd Ξ = 1,
            ⨆ a : (ZMod q)ˣ, |(π[S](x; q, a) : ℝ) - π[S](x) / (φ q)| := by
        gcongr
        intro i hi₁ hi₂
        simp only [Finset.mem_filter, Finset.mem_Icc, not_and, and_imp] at hi₁ hi₂
        apply iSup_nonneg
        grind
    _ ≤ _ := hc₂ x hx

lemma hasLevelOfDistribution_of_nonpos {S : Set ℕ} {θ : ℝ} (hθ : θ ≤ 0) {Ξ : ℕ} :
    HasLevelOfDistribution S θ Ξ :=
  hasLevelOfDistribution_of_le hasLevelOfDistribution_zero hθ

end Nat
end

/- PrimeGapsTheory.NumberTheory.BombieriVinogradov -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/





/-! # The Bombieri-Vinogradov theorem

The Bombieri-Vinogradov theorem, packaged as a proposition that is carried as a hypothesis
throughout the development, together with its standard reformulations.

## Main definitions

* `BombieriVinogradov`: the assertion that `ℕ` has level of distribution `θ` for all `θ < 1 / 2`.

## Main results

* `hasLevelOfDistribution_Prime`: the primes have level of distribution `θ` for all `θ < 1 / 2`.
* `bombieriVinogradov_explicit`: the estimate with an explicit constant.
* `bombieriVinogradov_bigO`: the estimate in big-`O` form.
-/


open Nat Real Finset Filter Asymptotics

/-- The **Bombieri-Vinogradov Theorem**, as a proposition.

`ℕ` has level of distribution `θ` for all `θ < 1 / 2`.

This will be a hypothesis throughout.
-/
def BombieriVinogradov : Prop :=
  ∀ θ < (1 / 2 : ℝ), ∀ A ≥ (1 : ℝ), ∃ c > (0 : ℝ), ∀ x ≥ (3 : ℝ),
    ∑ q ∈ Icc (1 : ℕ) ⌊x ^ θ⌋₊, ⨆ a : (ZMod q)ˣ, |(π(x; q, a) - π(x) / φ q : ℝ)| ≤ c * x / x.log ^ A

theorem BombieriVinogradov.hasLevelOfDistribution (hBV : BombieriVinogradov)
    {θ : ℝ} (hθ : θ < 1 / 2) : HasLevelOfDistribution Set.univ θ 1 := by
  simpa [HasLevelOfDistribution] using hBV _ hθ

/-- The **Bombieri-Vinogradov Theorem**.

The set of all primes has level of distribution `θ` for all `θ < 1 / 2`.
-/
theorem hasLevelOfDistribution_Prime (hBV : BombieriVinogradov) {θ : ℝ} (hθ : θ < 1 / 2) :
    HasLevelOfDistribution Nat.Prime θ 1 := by
  rw [← Set.univ_inter Nat.Prime, hasLevelOfDistribution_inter_Prime]
  exact hBV.hasLevelOfDistribution hθ

/-- The **Bombieri-Vinogradov Theorem** (Explicit Formulation).

For all real numbers `θ < 1 / 2` and `A ≥ 1`, there is some constant `C > 0` (which depends on `A`)
such that for all `X ≥ 3`, the following inequality holds:
`∑_{q ≤ X^θ} max_{(q, a) = 1} |π(X; q, a) - π(X) / φ(q)| ≤ C A X / log(X)^A`.
-/
theorem bombieriVinogradov_explicit (hBV : BombieriVinogradov)
    {θ : ℝ} (hθ : θ < 1 / 2) {A : ℝ} (hA : 1 ≤ A) :
    ∃ C > (0 : ℝ), ∀ X ≥ (3 : ℝ), ∑ q ∈ Finset.Icc (1 : ℕ) ⌊X ^ θ⌋₊,
        ⨆ a : (ZMod q)ˣ, |(π(X; q, a) : ℝ) - (π(X) : ℝ) / q.totient| ≤
      C * X / (log X) ^ A := by
  simpa [BombieriVinogradov, hasLevelOfDistribution_def, Real.primeCountingWithin_univ,
    Real.primeCountingZModWithin_univ] using hBV θ hθ A hA

/-- The **Bombieri-Vinogradov Theorem** (Asymptotic Formulation).

This is a slightly weaker version of the Bombieri-Vinogradov Theorem, in that it does not strictly
require X ≥ 3, just that X be tending to infinity.
-/
theorem bombieriVinogradov_bigO (hBV : BombieriVinogradov)
    {θ : ℝ} (hθ : θ < 1 / 2) {A : ℝ} (hA : 1 ≤ A) :
    (fun X : ℝ ↦ ∑ q ∈ Finset.Icc (1 : ℕ) ⌊X ^ θ⌋₊,
      ⨆ a : (ZMod q)ˣ, |(π(X; q, a) : ℝ) - (π(X) : ℝ) / q.totient|) =O[atTop]
    (fun X : ℝ ↦ X / X.log ^ A) := by
  obtain ⟨C, hC_pos, hC⟩ := bombieriVinogradov_explicit hBV hθ hA
  rw [isBigO_atTop_iff_eventually_exists, eventually_atTop]
  refine ⟨3, fun b hb ↦ ⟨C, fun X hX ↦ ?_⟩⟩
  specialize hC X (by linarith)
  calc ‖∑ q ∈ Finset.Icc 1 ⌊X ^ θ⌋₊, ⨆ a : (ZMod q)ˣ, |(π(X; q, a) : ℝ) - π(X) / q.totient|‖
    _ = |(∑ q ∈ Finset.Icc 1 ⌊X ^ θ⌋₊,
            ⨆ a : (ZMod q)ˣ, |(π(X; q, a) : ℝ) - π(X) / q.totient| : ℝ)| := norm_eq_abs _
    _ = ∑ q ∈ Finset.Icc 1 ⌊X ^ θ⌋₊, ⨆ a : (ZMod q)ˣ, |(π(X; q, a) : ℝ) - π(X) / q.totient| :=
      abs_of_nonneg <| Finset.sum_nonneg fun _ _ ↦ iSup_nonneg fun _ ↦ abs_nonneg _
    _ ≤ C * X / (log X) ^ A := hC
    _ ≤ ‖C * X / (log X) ^ A‖ := le_norm_self _
    _ = C * ‖X / (log X) ^ A‖ := by
      rw [mul_div_assoc, norm_mul, norm_of_nonneg hC_pos.le]
end


