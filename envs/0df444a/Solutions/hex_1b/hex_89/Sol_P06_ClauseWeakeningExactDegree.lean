-- Prove2me | solution 1 for P06_ClauseWeakeningExactDegree
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T07:00:04.808808+00:00
-- url     : https://prove2.me/submissions/2dd5cb4d-1da9-459a-8d49-9b39b4d5a69d

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Definitions.hex_e3.hex_79.Def_P06_ClauseWeakeningEncoding

set_option maxHeartbeats 500000

/-!
P06-06 clause weakening and tautological repair, in the ordinary total-degree
model over F₂.  The source ring contains all original Boolean variables, one
original-clause slot, and one native Boolean-axiom slot per variable.
-/
namespace P06ClauseWeakening

open MvPolynomial
open scoped BigOperators

abbrev F2 := ZMod 2
abbrev Poly (α : Type*) := MvPolynomial α F2
/-- Substitution by constants or degree-at-most-one polynomials cannot raise
ordinary total degree. -/
theorem totalDegree_aeval_le {α β R S : Type*}
    [DecidableEq α] [CommSemiring R] [CommSemiring S] [Algebra R S]
    (f : α → MvPolynomial β S)
    (hf : ∀ i, (f i).totalDegree ≤ 1)
    (p : MvPolynomial α R) :
    (aeval f p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  calc
    (∑ e ∈ p.support, aeval f (monomial e (coeff e p))).totalDegree
        ≤ p.support.sup (fun e => (aeval f (monomial e (coeff e p))).totalDegree) :=
      MvPolynomial.totalDegree_finsetSum _ _
    _ ≤ p.totalDegree := by
      apply Finset.sup_le
      intro e he
      rw [MvPolynomial.aeval_monomial]
      have hprod :
          (e.prod fun i n => f i ^ n).totalDegree ≤ e.sum fun _ n => n := by
        calc
          (e.prod fun i n => f i ^ n).totalDegree
              ≤ ∑ i ∈ e.support, (f i ^ e i).totalDegree :=
            MvPolynomial.totalDegree_finsetProd _ _
          _ ≤ ∑ i ∈ e.support, e i := by
            apply Finset.sum_le_sum
            intro i hi
            calc
              (f i ^ e i).totalDegree ≤ e i * (f i).totalDegree :=
                MvPolynomial.totalDegree_pow _ _
              _ ≤ e i * 1 := Nat.mul_le_mul_left (e i) (hf i)
              _ = e i := by simp
          _ = e.sum fun _ n => n := by simp [Finsupp.sum]
      calc
        (algebraMap R (MvPolynomial β S) (coeff e p) *
            e.prod fun i n => f i ^ n).totalDegree
            ≤ (algebraMap R (MvPolynomial β S) (coeff e p)).totalDegree +
                (e.prod fun i n => f i ^ n).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
        _ ≤ 0 + e.sum (fun _ n => n) := by
          exact Nat.add_le_add (by simp) hprod
        _ ≤ p.totalDegree := by
          simpa using MvPolynomial.le_totalDegree (p := p) he

/-- Multiplication by one variable raises ordinary total degree by exactly one. -/
theorem totalDegree_mul_variable {σ R : Type*} [DecidableEq σ]
    [CommSemiring R] [Nontrivial R] (p : MvPolynomial σ R) (i : σ)
    (hp : p ≠ 0) :
    (p * X i).totalDegree = p.totalDegree + 1 := by
  classical
  unfold MvPolynomial.totalDegree
  rw [MvPolynomial.support_mul_X, Finset.sup_map]
  have hshift (e : σ →₀ ℕ) :
      (addRightEmbedding (Finsupp.single i 1) e).sum (fun _ n => n) =
        e.sum (fun _ n => n) + 1 := by
    simp [Finsupp.sum_add_index']
  have hne : p.support.Nonempty :=
    MvPolynomial.support_nonempty.mpr hp
  have hmax := Finset.exists_mem_eq_sup p.support hne
    (fun e : σ →₀ ℕ => e.sum (fun _ n => n))
  rcases hmax with ⟨e, he, hsum⟩
  change p.support.sup
      (fun d : σ →₀ ℕ =>
        (addRightEmbedding (Finsupp.single i 1) d).sum
          (fun _ n => n)) =
    p.support.sup (fun d : σ →₀ ℕ => d.sum (fun _ n => n)) + 1
  apply le_antisymm
  · apply Finset.sup_le
    intro d hd
    rw [hshift]
    exact Nat.add_le_add_right
      (Finset.le_sup (f := fun d : σ →₀ ℕ => d.sum (fun _ n => n)) hd) 1
  · calc
      p.support.sup (fun d : σ →₀ ℕ => d.sum (fun _ n => n)) + 1 =
          e.sum (fun _ n => n) + 1 := by rw [hsum]
      _ = (addRightEmbedding (Finsupp.single i 1) e).sum
          (fun _ n => n) := (hshift e).symm
      _ ≤ p.support.sup
          (fun d : σ →₀ ℕ =>
            (addRightEmbedding (Finsupp.single i 1) d).sum
              (fun _ n => n)) :=
        Finset.le_sup
          (f := fun d : σ →₀ ℕ =>
            (addRightEmbedding (Finsupp.single i 1) d).sum
              (fun _ n => n)) he

/-- If the quotient by a source variable is nonzero, setting that variable to
one can lower total degree by at most one. -/
theorem degree_drop_eval_one {α β R : Type*} [DecidableEq α]
    [CommSemiring R] [Nontrivial R]
    (f : α → MvPolynomial β R) (hf : ∀ j, (f j).totalDegree ≤ 1)
    (i : α) (hi : f i = 1) (T U : MvPolynomial α R)
    (hT : T = U * X i) (hU : U ≠ 0) :
    (aeval f T).totalDegree + 1 ≤ T.totalDegree := by
  have hdegree := totalDegree_mul_variable U i hU
  have heval : aeval f (U * X i) = aeval f U := by
    rw [map_mul, MvPolynomial.aeval_X, hi, mul_one]
  calc
    (aeval f T).totalDegree + 1 =
        (aeval f (U * X i)).totalDegree + 1 := by rw [hT]
    _ = (aeval f U).totalDegree + 1 := by rw [heval]
    _ ≤ U.totalDegree + 1 :=
      Nat.add_le_add_right (totalDegree_aeval_le f hf U) 1
    _ = T.totalDegree := by rw [hT]; exact hdegree.symm

/-- Evaluating the distinguished `none` variable at zero is polynomial
evaluation at zero under `optionEquivLeft`; hence it forces divisibility by
that variable. -/
theorem optionSlot_dvd_of_zero {α : Type*} [DecidableEq α]
    (f : Option α → Poly α) (hzeroSlot : f none = 0)
    (hother : ∀ i, f (some i) = X i)
    (T : Poly (Option α)) (hzero : aeval f T = 0) :
    X none ∣ T := by
  let φ : Poly (Option α) →+* Poly α := (aeval f).toRingHom
  let ψ : Poly (Option α) →+* Poly α :=
    (Polynomial.evalRingHom (0 : Poly α)).comp
      (MvPolynomial.optionEquivLeft F2 α).toRingEquiv.toRingHom
  have hmaps : φ = ψ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [φ, ψ]
    · intro i
      cases i with
      | none => simp [φ, ψ, hzeroSlot]
      | some a => simp [φ, ψ, hother]
  have hEval : (MvPolynomial.optionEquivLeft F2 α T).eval 0 = 0 := by
    change φ T = 0 at hzero
    rw [hmaps] at hzero
    simpa [ψ] using hzero
  have hdiv : Polynomial.X ∣ MvPolynomial.optionEquivLeft F2 α T := by
    apply Polynomial.X_dvd_iff.mpr
    rw [Polynomial.coeff_zero_eq_eval_zero]
    exact hEval
  refine ⟨(MvPolynomial.optionEquivLeft F2 α).symm hdiv.choose, ?_⟩
  apply (MvPolynomial.optionEquivLeft F2 α).injective
  rw [map_mul, MvPolynomial.optionEquivLeft_X_none]
  simpa using hdiv.choose_spec

/-- Vanishing at zero makes a polynomial in the clause slot divisible by that
slot; this is proved from its constant coefficient, not assumed. -/
theorem clauseSlot_dvd_of_zero {R : Type*} [Semiring R]
    (T : Polynomial R) (hzero : T.eval 0 = 0) : Polynomial.X ∣ T := by
  apply Polynomial.X_dvd_iff.mpr
  rw [Polynomial.coeff_zero_eq_eval_zero]
  exact hzero

/-- A zero-slot identity therefore admits an actual polynomial quotient by the
original-clause slot. -/
theorem clauseSlot_quotient {R : Type*} [Semiring R]
    (T : Polynomial R) (hzero : T.eval 0 = 0) :
    ∃ U : Polynomial R, Polynomial.X * U = T := by
  obtain ⟨U, hU⟩ := clauseSlot_dvd_of_zero T hzero
  exact ⟨U, hU.symm⟩


variable {V : Type*} [DecidableEq V]

noncomputable section

/-- The native Boolean tautology `x²+x` over F₂. -/
def boolAxiom (x : V) : Poly V := X x ^ 2 + X x

/-- A signed falsifier factor: `x` falsifies a negative literal, while
`1+x` falsifies a positive literal. -/
def falsifier (positive : Bool) (x : V) : Poly V :=
  if positive then 1 + X x else X x
/-- Replace every positive monomial exponent by its support indicator. -/
def weakFactor {k : ℕ} (e : Fin k →₀ ℕ) (i : Fin k) : Poly (Fin k) :=
  if e i = 0 then 1 else X i

def weakMonomial {k : ℕ} (e : Fin k →₀ ℕ) (c : F2) : Poly (Fin k) :=
  C c * ∏ i : Fin k, weakFactor e i

def weakPolynomial {k : ℕ} (p : Poly (Fin k)) : Poly (Fin k) :=
  ∑ e ∈ p.support, weakMonomial e (coeff e p)

private theorem weakFactor_degreeOf {k : ℕ} (e : Fin k →₀ ℕ)
    (i j : Fin k) :
    (weakFactor e j).degreeOf i ≤ if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst j
    by_cases he : e i = 0 <;> simp [weakFactor, he]
  · by_cases he : e j = 0 <;>
      simp [weakFactor, he, hij, degreeOf_X_of_ne]

private theorem weakMonomial_degreeOf {k : ℕ} (e : Fin k →₀ ℕ)
    (c : F2) (i : Fin k) :
    (weakMonomial e c).degreeOf i ≤ 1 := by
  unfold weakMonomial
  calc
    (C c * ∏ j : Fin k, weakFactor e j).degreeOf i ≤
        (C c).degreeOf i + (∏ j : Fin k, weakFactor e j).degreeOf i :=
      degreeOf_mul_le _ _ _
    _ ≤ ∑ j : Fin k, (weakFactor e j).degreeOf i := by
      simp only [degreeOf_C, zero_add]
      exact degreeOf_prod_le i Finset.univ (fun j => weakFactor e j)
    _ ≤ ∑ j : Fin k, (if i = j then 1 else 0) := by
      apply Finset.sum_le_sum
      intro j hj
      exact weakFactor_degreeOf e i j
    _ = 1 := by simp

private theorem weakPolynomial_degreeOf {k : ℕ} (p : Poly (Fin k))
    (i : Fin k) : (weakPolynomial p).degreeOf i ≤ 1 := by
  classical
  unfold weakPolynomial
  calc
    (∑ e ∈ p.support, weakMonomial e (coeff e p)).degreeOf i ≤
        p.support.sup (fun e => (weakMonomial e (coeff e p)).degreeOf i) :=
      degreeOf_sum_le i p.support (fun e => weakMonomial e (coeff e p))
    _ ≤ 1 := by
      apply Finset.sup_le
      intro e he
      exact weakMonomial_degreeOf e (coeff e p) i

private theorem weakMonomial_totalDegree_le {k : ℕ}
    (e : Fin k →₀ ℕ) (c : F2) :
    (weakMonomial e c).totalDegree ≤ e.sum fun _ n => n := by
  unfold weakMonomial
  calc
    (C c * ∏ i : Fin k, weakFactor e i).totalDegree ≤
        (C c).totalDegree + (∏ i : Fin k, weakFactor e i).totalDegree :=
      MvPolynomial.totalDegree_mul _ _
    _ ≤ ∑ i : Fin k, (weakFactor e i).totalDegree := by
      simp only [MvPolynomial.totalDegree_C, zero_add]
      exact MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ ∑ i : Fin k, (if e i = 0 then 0 else 1) := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases he : e i = 0 <;> simp [weakFactor, he]
    _ ≤ e.sum fun _ n => n := by
      rw [e.sum_fintype (fun _ n => n) (fun _ => rfl)]
      apply Finset.sum_le_sum
      intro i hi
      by_cases he : e i = 0
      · simp [he]
      · simp [he]
        omega

private theorem weakPolynomial_totalDegree_le {k : ℕ}
    (p : Poly (Fin k)) :
    (weakPolynomial p).totalDegree ≤ p.totalDegree := by
  classical
  unfold weakPolynomial
  calc
    (∑ e ∈ p.support, weakMonomial e (coeff e p)).totalDegree ≤
        p.support.sup (fun e => (weakMonomial e (coeff e p)).totalDegree) :=
      MvPolynomial.totalDegree_finsetSum _ _
    _ ≤ p.totalDegree := by
      apply Finset.sup_le
      intro e he
      exact (weakMonomial_totalDegree_le e (coeff e p)).trans
        (MvPolynomial.le_totalDegree he)

private theorem eval_weakFactor {k : ℕ} (e : Fin k →₀ ℕ)
    (a : Fin k → F2) (i : Fin k) :
    aeval a (weakFactor e i) = if e i = 0 then 1 else a i := by
  unfold weakFactor
  split_ifs <;> simp

private theorem zmodTwo_pow (a : F2) (n : ℕ) :
    a ^ n = if n = 0 then 1 else a := by
  have hval : a.val = 0 ∨ a.val = 1 := by
    have hlt := ZMod.val_lt a
    omega
  rw [← ZMod.natCast_zmod_val a]
  rcases hval with h | h
  · rw [h]
    cases n <;> simp
  · rw [h]
    cases n <;> simp

private theorem f2_add_self (a : F2) : a + a = 0 := by
  have htwo : (2 : F2) = 0 := ZMod.natCast_self 2
  rw [← two_mul, htwo, zero_mul]

private theorem weakPolynomial_eval {k : ℕ} (p : Poly (Fin k))
    (a : Fin k → F2) :
    aeval a (weakPolynomial p) = aeval a p := by
  classical
  calc
    aeval a (weakPolynomial p) =
        ∑ e ∈ p.support, aeval a (weakMonomial e (coeff e p)) := by
      unfold weakPolynomial
      rw [map_sum]
    _ = ∑ e ∈ p.support, aeval a (monomial e (coeff e p)) := by
      apply Finset.sum_congr rfl
      intro e he
      calc
        aeval a (weakMonomial e (coeff e p)) =
            coeff e p * ∏ i : Fin k, (if e i = 0 then 1 else a i) := by
          rw [weakMonomial, map_mul, map_prod, MvPolynomial.aeval_C]
          simp [eval_weakFactor]
        _ = aeval a (monomial e (coeff e p)) := by
          rw [MvPolynomial.aeval_monomial]
          simp [Finsupp.prod_fintype, zmodTwo_pow]
    _ = aeval a p := by
      rw [← map_sum, ← p.as_sum]

private theorem falsifierFactor_degreeOf {k : ℕ}
    (positive : Fin k → Bool) (i j : Fin k) :
    (falsifier (positive j) j).degreeOf i ≤ if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst j
    by_cases hp : positive i
    · have h := degreeOf_add_le i (1 : Poly (Fin k)) (X i)
      simpa [falsifier, hp] using h
    · simp [falsifier, hp]
  · by_cases hp : positive j
    · have h := degreeOf_add_le i (1 : Poly (Fin k)) (X j)
      simpa [falsifier, hp, degreeOf_X_of_ne, hij] using h
    · simp [falsifier, hp, degreeOf_X_of_ne, hij]

private theorem falsifierFactor_totalDegree {k : ℕ}
    (positive : Fin k → Bool) (i : Fin k) :
    (falsifier (positive i) i).totalDegree = 1 := by
  by_cases hp : positive i
  · simp only [falsifier, hp, ↓reduceIte]
    have hlt :
        ((1 : MvPolynomial (Fin k) F2).totalDegree) <
          ((X i : MvPolynomial (Fin k) F2).totalDegree) := by simp
    rw [MvPolynomial.totalDegree_add_eq_right_of_totalDegree_lt
      (p := (X i : MvPolynomial (Fin k) F2))
      (q := (1 : MvPolynomial (Fin k) F2)) hlt]
    simp
  · simp [falsifier, hp]

private theorem falsifierFactor_ne_zero {k : ℕ}
    (positive : Fin k → Bool) (i : Fin k) :
    falsifier (positive i) i ≠ 0 := by
  intro h
  have := congrArg (fun p : Poly (Fin k) => p.totalDegree) h
  rw [falsifierFactor_totalDegree] at this
  simp at this

/-- The signed falsifier product on k distinct Boolean variables has ordinary
total degree k, witnessed by its full-support top monomial. -/
theorem falsifierProduct_totalDegree {k : ℕ}
    (positive : Fin k → Bool) :
    (∏ i : Fin k, falsifier (positive i) i).totalDegree = k := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hprod (s : Finset (Fin k)) :
      (∏ i ∈ s, falsifier (positive i) i).totalDegree = s.card := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s his ih =>
      have hs : (∏ j ∈ s, falsifier (positive j) j) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun j hj => falsifierFactor_ne_zero positive j)
      rw [Finset.prod_insert his,
        MvPolynomial.totalDegree_mul_of_isDomain
          (falsifierFactor_ne_zero positive i) hs, ih]
      rw [falsifierFactor_totalDegree positive i,
        Finset.card_insert_of_notMem his]
      omega
  simpa using hprod (Finset.univ : Finset (Fin k))

/-- Every polynomial agreeing with the signed falsifier product on the Boolean
cube has total degree at least k, with no multilinearity assumption on q. -/
theorem booleanAgreement_degree_lower {k : ℕ} (positive : Fin k → Bool)
    (q : Poly (Fin k))
    (hq : ∀ a : Fin k → F2,
      aeval a q = aeval a
        (∏ i : Fin k, falsifier (positive i) i)) :
    k ≤ q.totalDegree := by
  classical
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let target : Poly (Fin k) :=
    ∏ i : Fin k, falsifier (positive i) i

  have hmult : ∀ i : Fin k, (weakPolynomial q - target).degreeOf i ≤ 1 := by
    intro i
    have hqdeg := weakPolynomial_degreeOf q i
    have htdeg : target.degreeOf i ≤ 1 := by
      unfold target
      calc
        (∏ j : Fin k, falsifier (positive j) j).degreeOf i ≤
            ∑ j : Fin k, (falsifier (positive j) j).degreeOf i :=
          degreeOf_prod_le i Finset.univ _
        _ ≤ ∑ j : Fin k, (if i = j then 1 else 0) := by
          exact Finset.sum_le_sum (fun j hj =>
            falsifierFactor_degreeOf positive i j)
        _ = 1 := by simp
    have hsub := degreeOf_sub_le i (weakPolynomial q) target
    exact hsub.trans (max_le hqdeg htdeg)
  have hvan : ∀ a : Fin k → F2, aeval a (weakPolynomial q - target) = 0 := by
    intro a
    rw [map_sub, weakPolynomial_eval, hq, sub_self]
  have hmult' : ∀ i : Fin k,
      (weakPolynomial q - target).degreeOf i <
        (Finset.univ : Finset F2).card := by
    intro i
    simpa using hmult i
  have heqzero :=
    MvPolynomial.eq_zero_of_eval_zero_at_prod_finset
      (weakPolynomial q - target) (fun _ : Fin k => Finset.univ) hmult'
      (by intro a ha; exact hvan a)
  have heq : weakPolynomial q = target := sub_eq_zero.mp heqzero
  calc
    k = target.totalDegree := (falsifierProduct_totalDegree positive).symm
    _ = (weakPolynomial q).totalDegree := by rw [← heq]
    _ ≤ q.totalDegree := weakPolynomial_totalDegree_le q



/-- Joint source variables: original variables, an original-clause slot,
and all native Boolean slots. -/
abbrev SourceVar (V : Type*) := Sum V (Sum Unit V)
def bitValue (b : Bool) : F2 := if b then 0 else 1

def oldClauseProduct {m k : ℕ} (positive : Fin m → Bool) :
    Poly (Fin m ⊕ Fin k) :=
  ∏ i : Fin m, falsifier (positive i) (Sum.inl i)

def freshClauseProduct {m k : ℕ} (positive : Fin k → Bool) :
    Poly (Fin m ⊕ Fin k) :=
  ∏ i : Fin k, falsifier (positive i) (Sum.inr i)

def weakeningSourceProjection {m k : ℕ} (positive : Fin m → Bool) :
    SourceVar (Fin m ⊕ Fin k) → Poly (Option (Fin k))
  | Sum.inl (Sum.inl i) => C (bitValue (positive i))
  | Sum.inl (Sum.inr i) => X (some i)
  | Sum.inr (Sum.inl ()) => X none
  | Sum.inr (Sum.inr _) => 0

def weakeningZeroMap {m k : ℕ} (positive : Fin m → Bool) :
    (Fin m ⊕ Fin k) → Poly (Fin k)
  | Sum.inl i => C (bitValue (positive i))
  | Sum.inr j => X j

def weakeningBooleanPoint {m k : ℕ} (oldPositive : Fin m → Bool)
    (a : Fin k → F2) : SourceVar (Fin m ⊕ Fin k) → F2
  | Sum.inl (Sum.inl i) => bitValue (oldPositive i)
  | Sum.inl (Sum.inr i) => a i
  | Sum.inr (Sum.inl ()) => 1
  | Sum.inr (Sum.inr _) => 0

/-- Keep the ordinary variables and zero every source slot. -/
def zeroSlots (V : Type*) : SourceVar V → Poly V
  | Sum.inl x => X x
  | Sum.inr _ => 0

/-- The original clause slot is replaced by its source polynomial and each
native slot by the corresponding Boolean axiom. -/
def clauseSubstitution (old : Poly V) : SourceVar V → Poly V
  | Sum.inl x => X x
  | Sum.inr (Sum.inl _) => old
  | Sum.inr (Sum.inr x) => boolAxiom x

/-- Exact semantic contract for a clause-slot zero-slot lift. -/
def IsClauseLift (old target : Poly V) (S : Poly (SourceVar V)) : Prop :=
  aeval (zeroSlots V) S = 0 ∧ aeval (clauseSubstitution old) S = target

private theorem falsifier_totalDegree {α : Type*} [DecidableEq α]
    (positive : Bool) (i : α) :
    (falsifier positive i).totalDegree = 1 := by
  classical
  unfold falsifier
  split_ifs with hp
  · have hlt :
        ((1 : MvPolynomial α F2).totalDegree) <
          ((X i : MvPolynomial α F2).totalDegree) := by
      simp only [MvPolynomial.totalDegree_one, MvPolynomial.totalDegree_X]
      decide
    rw [MvPolynomial.totalDegree_add_eq_right_of_totalDegree_lt
      (p := (X i : MvPolynomial α F2))
      (q := (1 : MvPolynomial α F2)) hlt]
    simp
  · simp [falsifier, hp]


/-- Any zero-slot lift of a normalized clause product weakened by k fresh
distinct literals has degree at least k+1, with no linearity restriction on
the source polynomial. -/
theorem weakeningLift_degree_lower {m k : ℕ}
    (oldPositive : Fin m → Bool) (newPositive : Fin k → Bool)
    (S : Poly (SourceVar (Fin m ⊕ Fin k)))
    (hS : IsClauseLift (oldClauseProduct oldPositive)
      (oldClauseProduct oldPositive * freshClauseProduct newPositive) S) :
    k + 1 ≤ S.totalDegree := by
  classical
  let zMap := weakeningZeroMap (m := m) (k := k) oldPositive
  let projection := weakeningSourceProjection (m := m) (k := k) oldPositive
  let T : Poly (Option (Fin k)) := aeval projection S
  let zeroY : Option (Fin k) → Poly (Fin k)
    | none => 0
    | some i => X i
  have hzero : aeval zeroY T = 0 := by
    have h := congrArg (aeval zMap) hS.1
    rw [MvPolynomial.comp_aeval_apply] at h
    have hfun : (fun s => aeval zMap (zeroSlots _ s)) =
        (fun s => aeval zeroY (projection s)) := by
      funext s
      cases s with
      | inl v =>
        cases v with
        | inl i => simp [projection, weakeningSourceProjection, zMap,
            weakeningZeroMap, zeroSlots, zeroY, bitValue]
        | inr i => simp [projection, weakeningSourceProjection, zMap,
            weakeningZeroMap, zeroSlots, zeroY]
      | inr v =>
        cases v with
        | inl u =>
          cases u
          simp [projection, weakeningSourceProjection, zeroSlots, zeroY]
        | inr i => simp [projection, weakeningSourceProjection,
            zeroSlots, zeroY]
    change aeval zeroY (aeval projection S) = 0
    rw [MvPolynomial.comp_aeval_apply, ← hfun]
    exact h
  have hdiv := optionSlot_dvd_of_zero (α := Fin k) zeroY
      (by rfl) (by intro i; rfl) T hzero
  obtain ⟨U, hTU⟩ := hdiv
  let yOne : Option (Fin k) → Poly (Fin k)
    | none => 1
    | some i => X i
  let q : Poly (Fin k) := aeval yOne T
  have hOld (a : Fin k → F2) :
      aeval (fun v : Fin m ⊕ Fin k =>
        Sum.elim (fun i => bitValue (oldPositive i)) a v)
        (oldClauseProduct oldPositive) = 1 := by
    unfold oldClauseProduct
    rw [map_prod]
    apply Finset.prod_eq_one
    intro i hi
    by_cases hp : oldPositive i <;> simp [falsifier, bitValue, hp]
  have hBool (a : Fin k → F2) (v : Fin m ⊕ Fin k) :
      aeval (fun v' : Fin m ⊕ Fin k =>
        Sum.elim (fun i => bitValue (oldPositive i)) a v')
        (boolAxiom v) = 0 := by
    cases v with
    | inl i =>
      simp only [boolAxiom, map_add, map_pow, MvPolynomial.aeval_X]
      rw [zmodTwo_pow]
      exact f2_add_self _
    | inr i =>
      simp only [boolAxiom, map_add, map_pow, MvPolynomial.aeval_X]
      rw [zmodTwo_pow]
      exact f2_add_self _
  have hAgree : ∀ a : Fin k → F2,
      aeval a q = aeval a
        (∏ i : Fin k, falsifier (newPositive i) i) := by
    intro a
    let evalOld : (Fin m ⊕ Fin k) → F2 :=
      fun v => Sum.elim (fun i => bitValue (oldPositive i)) a v
    let point := weakeningBooleanPoint oldPositive a
    have hcomp : aeval a q = aeval point S := by
      dsimp [q, T, point]
      calc
        aeval a (aeval yOne (aeval projection S)) =
            aeval (fun o => aeval a (yOne o)) (aeval projection S) :=
          MvPolynomial.comp_aeval_apply _ _ _
        _ = aeval (fun s => aeval (fun o => aeval a (yOne o)) (projection s)) S :=
          MvPolynomial.comp_aeval_apply _ _ _
        _ = aeval point S := by
          apply congrArg (fun f : SourceVar (Fin m ⊕ Fin k) → F2 => aeval f S)
          funext s
          cases s with
          | inl v =>
            cases v with
            | inl i => simp [point, weakeningBooleanPoint, yOne, projection,
                weakeningSourceProjection, bitValue]
            | inr i => simp [point, weakeningBooleanPoint, yOne, projection,
                weakeningSourceProjection]
          | inr v =>
            cases v with
            | inl u =>
              cases u
              simp [point, weakeningBooleanPoint, yOne, projection,
                weakeningSourceProjection]
            | inr i => simp [point, weakeningBooleanPoint, yOne, projection,
                weakeningSourceProjection]
    have hsub := congrArg (aeval evalOld) hS.2
    rw [MvPolynomial.comp_aeval_apply] at hsub
    have hNew : aeval evalOld (freshClauseProduct newPositive) =
        aeval a (∏ i : Fin k, falsifier (newPositive i) i) := by
      unfold freshClauseProduct
      simp only [map_prod]
      apply Finset.prod_congr rfl
      intro i hi
      by_cases hp : newPositive i <;>
        simp [falsifier, hp, evalOld, MvPolynomial.eval_X]
    have hfun : (fun s => aeval evalOld (clauseSubstitution
        (oldClauseProduct oldPositive) s)) =
        (fun s => point s) := by
      funext s
      cases s with
      | inl v =>
        cases v with
        | inl i => simp [point, weakeningBooleanPoint, clauseSubstitution,
            evalOld, MvPolynomial.aeval_X]
        | inr i => simp [point, weakeningBooleanPoint, clauseSubstitution,
            evalOld, MvPolynomial.aeval_X]
      | inr v =>
        cases v with
        | inl u =>
          cases u
          simp [point, weakeningBooleanPoint, clauseSubstitution, evalOld, hOld]
        | inr i => simp [point, weakeningBooleanPoint, clauseSubstitution, evalOld,
            hBool]
    rw [hfun] at hsub
    rw [hcomp, hsub]
    rw [map_mul, hOld a, hNew, one_mul]
  have hq_nonzero : q ≠ 0 := by
    intro hq0
    have h := hAgree (fun i => bitValue (newPositive i))
    rw [hq0] at h
    have hprod :
        aeval (fun i => bitValue (newPositive i))
          (∏ i : Fin k, falsifier (newPositive i) i) = 1 := by
      rw [map_prod]
      apply Finset.prod_eq_one
      intro i hi
      by_cases hp : newPositive i <;>
        simp [falsifier, bitValue, hp, MvPolynomial.aeval_X]
    rw [hprod] at h
    simp at h
  have hT_nonzero : T ≠ 0 := by
    intro h
    apply hq_nonzero
    simp [q, h]
  have hU : U ≠ 0 := by
    intro h
    apply hT_nonzero
    rw [hTU, h, mul_zero]
  have hUbound : (aeval yOne T).totalDegree + 1 ≤ T.totalDegree := by
    have hTU' : T = U * X none := by
      rw [hTU, mul_comm]
    apply degree_drop_eval_one yOne ?_ none rfl T U hTU' hU
    intro i
    cases i with
    | none => simp [yOne]
    | some j => simp [yOne]
  have hqbound := booleanAgreement_degree_lower newPositive q hAgree
  have hqbound' : k ≤ (aeval yOne T).totalDegree := by
    simpa [q] using hqbound
  have hTbound : T.totalDegree ≤ S.totalDegree :=
    totalDegree_aeval_le projection (by
      intro i
      cases i with
      | inl v =>
        cases v with
        | inl j => simp [projection, weakeningSourceProjection]
        | inr j => simp [projection, weakeningSourceProjection]
      | inr v =>
        cases v with
        | inl u =>
          cases u
          simp [projection, weakeningSourceProjection]
        | inr j => simp [projection, weakeningSourceProjection]) S
  omega

/-- The product of the `k` fresh, distinct, consistently signed falsifier
factors. The caller's disjointness premise records that these are new literals. -/
def freshProduct {k : ℕ} (positive : Fin k → Bool) (x : Fin k → V) :
    Poly V := ∏ j : Fin k, falsifier (positive j) (x j)

/-- The natural degree-`k+1` source candidate: original clause slot times all
new falsifier factors. -/
def weakeningCandidate {k : ℕ} (positive : Fin k → Bool)
    (x : Fin k → V) : Poly (SourceVar V) :=
  (X (Sum.inr (Sum.inl ())) : Poly (SourceVar V)) * ∏ j : Fin k,
    falsifier (positive j) (Sum.inl (x j) : SourceVar V)
/-- The explicit slot-times-new-literals witness has exactly k+1 degree. -/
theorem weakeningCandidate_fresh_totalDegree {m k : ℕ}
    (positive : Fin k → Bool) :
    (weakeningCandidate positive (fun j : Fin k => Sum.inr j :
      Fin k → (Fin m ⊕ Fin k))).totalDegree = k + 1 := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hf (j : Fin k) :
      falsifier (positive j)
        (Sum.inl (Sum.inr j) : SourceVar (Fin m ⊕ Fin k)) ≠ 0 := by
    intro h
    have hd := congrArg (fun p : Poly (SourceVar (Fin m ⊕ Fin k)) =>
      p.totalDegree) h
    rw [falsifier_totalDegree] at hd
    simp at hd
  have hprod (s : Finset (Fin k)) :
      (∏ j ∈ s, falsifier (positive j)
        (Sum.inl (Sum.inr j) : SourceVar (Fin m ⊕ Fin k))).totalDegree =
          s.card := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      have hs :
          (∏ i ∈ s, falsifier (positive i)
            (Sum.inl (Sum.inr i) : SourceVar (Fin m ⊕ Fin k))) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun i hi => hf i)
      rw [Finset.prod_insert hj,
        MvPolynomial.totalDegree_mul_of_isDomain (hf j) hs, ih,
        falsifier_totalDegree]
      rw [Finset.card_insert_of_notMem hj]
      omega
  have hslot :
      ((X (Sum.inr (Sum.inl ()) : SourceVar (Fin m ⊕ Fin k)) :
        Poly (SourceVar (Fin m ⊕ Fin k))).totalDegree) = 1 := by
    simp [MvPolynomial.totalDegree_X]
  have hprodNZ :
      (∏ j : Fin k, falsifier (positive j)
        (Sum.inl (Sum.inr j) : SourceVar (Fin m ⊕ Fin k))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j hj => hf j)
  have hslotNZ : (X (Sum.inr (Sum.inl ()) :
      SourceVar (Fin m ⊕ Fin k)) : Poly (SourceVar (Fin m ⊕ Fin k))) ≠ 0 :=
    X_ne_zero _
  unfold weakeningCandidate
  rw [MvPolynomial.totalDegree_mul_of_isDomain hslotNZ hprodNZ,
    hslot, hprod (Finset.univ : Finset (Fin k))]
  simp [Nat.add_comm]



/-- Any nonzero target has no degree-zero zero-slot lift, even when the source
polynomial is otherwise unrestricted. -/
theorem clauseLift_nonzero_degree (old target : Poly V)
    (S : Poly (SourceVar V)) (hS : IsClauseLift old target S)
    (htarget : target ≠ 0) : 1 ≤ S.totalDegree := by
  by_contra hdeg
  have hdeg0 : S.totalDegree = 0 := by omega
  have hconst := (MvPolynomial.totalDegree_eq_zero_iff_eq_C).mp hdeg0
  rw [hconst] at hS
  have hc : S.coeff 0 = 0 := by
    simpa [IsClauseLift, zeroSlots] using hS.1
  have hS0 : S = 0 := by
    rw [hconst, hc]
    simp
  rw [hS0] at hS
  apply htarget
  simpa [IsClauseLift] using hS.2.symm

/-- The weakening candidate satisfies both polynomial identities, with the
source substitution performed in the original F₂ polynomial ring. -/
theorem weakeningCandidate_isLift {k : ℕ} (old : Poly V)
    (positive : Fin k → Bool) (x : Fin k → V) :
    IsClauseLift old (old * freshProduct positive x)
      (weakeningCandidate positive x) := by
  constructor
  · change aeval (zeroSlots V) (weakeningCandidate positive x) = 0
    simp [weakeningCandidate, zeroSlots, MvPolynomial.aeval_X]
  · change aeval (clauseSubstitution old) (weakeningCandidate positive x) =
      old * freshProduct positive x
    have hY : aeval (clauseSubstitution old)
        (X (Sum.inr (Sum.inl ())) : Poly (SourceVar V)) = old := by
      simp [MvPolynomial.aeval_X, clauseSubstitution]
    have hX (v : SourceVar V) :
        aeval (clauseSubstitution old) (X v : Poly (SourceVar V)) =
          clauseSubstitution old v := by
      exact MvPolynomial.aeval_X (f := clauseSubstitution old) v
    have hfactor (j : Fin k) :
        aeval (clauseSubstitution old)
            (falsifier (positive j) (Sum.inl (x j) : SourceVar V)) =
          falsifier (positive j) (x j) := by
      unfold falsifier
      split <;> simp [hX, clauseSubstitution]
    change aeval (clauseSubstitution old)
        ((X (Sum.inr (Sum.inl ())) : Poly (SourceVar V)) *
          ∏ j : Fin k, falsifier (positive j) (Sum.inl (x j) : SourceVar V)) =
        old * freshProduct positive x
    rw [map_mul, hY, map_prod]
    exact congrArg (fun q : Poly V => old * q)
      (Finset.prod_congr rfl (fun j hj => hfactor j))

/-- For finite normalized source and fresh clauses, the explicit weakening
certificate is itself legal and attains the sharp minimum degree. This includes
the empty fresh clause (`k = 0`). -/
theorem weakening_exact {m k : ℕ}
    (oldPositive : Fin m → Bool) (newPositive : Fin k → Bool) :
    ∃ S : Poly (SourceVar (Fin m ⊕ Fin k)),
      IsClauseLift (oldClauseProduct oldPositive)
        (oldClauseProduct oldPositive * freshClauseProduct newPositive) S ∧
      S.totalDegree = k + 1 ∧
      ∀ T, IsClauseLift (oldClauseProduct oldPositive)
        (oldClauseProduct oldPositive * freshClauseProduct newPositive) T →
        k + 1 ≤ T.totalDegree := by
  let S : Poly (SourceVar (Fin m ⊕ Fin k)) :=
    weakeningCandidate newPositive (fun j : Fin k => Sum.inr j)
  have hS : IsClauseLift (oldClauseProduct oldPositive)
      (oldClauseProduct oldPositive * freshClauseProduct newPositive) S := by
    simpa [S, freshProduct, freshClauseProduct] using
      (weakeningCandidate_isLift (V := Fin m ⊕ Fin k)
        (oldClauseProduct oldPositive) newPositive
        (fun j : Fin k => Sum.inr j))
  refine ⟨S, hS, ?_, ?_⟩
  · simpa [S] using weakeningCandidate_fresh_totalDegree
      (m := m) (k := k) newPositive
  · intro T hT
    exact weakeningLift_degree_lower oldPositive newPositive T hT

/-- Set all Boolean-axiom slots to zero. -/
def booleanZeroMap : Sum V V → Poly V :=
  Sum.elim (fun x => (X x : Poly V)) (fun _ => 0)

/-- Substitute each Boolean-axiom slot by its native generator. -/
def booleanMap : Sum V V → Poly V :=
  Sum.elim (fun x => (X x : Poly V)) boolAxiom

/-- The zero-weakening edge case has exact minimum degree one for every
nonzero old clause polynomial. -/
theorem weakening_zero_exact (old : Poly V) (hold : old ≠ 0) :
    ∃ S : Poly (SourceVar V), IsClauseLift old old S ∧
      S.totalDegree = 1 ∧
      ∀ T, IsClauseLift old old T → 1 ≤ T.totalDegree := by
  let S : Poly (SourceVar V) := X (Sum.inr (Sum.inl ()))
  have hS : IsClauseLift old old S := by
    constructor
    · simp [S, IsClauseLift, zeroSlots, MvPolynomial.aeval_X]
    · simp [S, IsClauseLift, clauseSubstitution, MvPolynomial.aeval_X]
  refine ⟨S, hS, ?_, ?_⟩
  · simp [S, MvPolynomial.totalDegree_X]
  · intro T hT
    exact clauseLift_nonzero_degree old old T hT hold

/-- The Boolean-only source contract for repairing a clause with a complementary
pair: the target is the product of the pair's Boolean axiom and the remaining
signed falsifier factors. -/
def IsBooleanRepair (target : Poly V) (S : Poly (Sum V V)) : Prop :=
  aeval (booleanZeroMap (V := V)) S = 0 ∧
  aeval (booleanMap (V := V)) S = target

/-- The remaining `r` distinct signed factors in a one-complementary-pair
clause. -/
def repairProduct {r : ℕ} (positive : Fin r → Bool) (x : Fin r → V) :
    Poly V := ∏ j : Fin r, falsifier (positive j) (x j)

/-- Degree-`r+1` repair candidate `W_x * G`. -/
def repairCandidate {r : ℕ} (x₀ : V) (positive : Fin r → Bool)
    (x : Fin r → V) : Poly (Sum V V) :=
    (X (Sum.inr x₀) : Poly (Sum V V)) * ∏ j : Fin r,
    falsifier (positive j) (Sum.inl (x j))

theorem booleanMap_X (v : Sum V V) :
    aeval (booleanMap (V := V)) (X v : Poly (Sum V V)) = booleanMap v :=
  MvPolynomial.aeval_X (f := booleanMap (V := V)) v

theorem booleanZeroMap_X (v : Sum V V) :
    aeval (booleanZeroMap (V := V)) (X v : Poly (Sum V V)) = booleanZeroMap v :=
  MvPolynomial.aeval_X (f := booleanZeroMap (V := V)) v

/-- Any nonzero tautology target also forces at least one source factor. -/
theorem booleanRepair_nonzero_degree (target : Poly V)
    (S : Poly (Sum V V)) (hS : IsBooleanRepair target S)
    (htarget : target ≠ 0) : 1 ≤ S.totalDegree := by
  by_contra hdeg
  have hdeg0 : S.totalDegree = 0 := by omega
  have hconst := (MvPolynomial.totalDegree_eq_zero_iff_eq_C).mp hdeg0
  rw [hconst] at hS
  have hc : S.coeff 0 = 0 := by
    simpa [IsBooleanRepair, booleanZeroMap] using hS.1
  have hS0 : S = 0 := by
    rw [hconst, hc]
    simp
  rw [hS0] at hS
  apply htarget
  simpa [IsBooleanRepair] using hS.2.symm

theorem repairCandidate_isRepair {r : ℕ} (x₀ : V)
    (positive : Fin r → Bool) (x : Fin r → V) :
    IsBooleanRepair (boolAxiom x₀ * repairProduct positive x)
      (repairCandidate x₀ positive x) := by
  have hX0 := booleanZeroMap_X (V := V)
  have hX := booleanMap_X (V := V)
  change
    aeval (booleanZeroMap (V := V)) (repairCandidate x₀ positive x) = 0 ∧
    aeval (booleanMap (V := V)) (repairCandidate x₀ positive x) =
      boolAxiom x₀ * repairProduct positive x
  constructor
  · have hw := hX0 (Sum.inr x₀)
    have hw0 : aeval (booleanZeroMap (V := V))
        (X (Sum.inr x₀) : Poly (Sum V V)) = 0 := by
      simpa [booleanZeroMap] using hw
    have hfactor (j : Fin r) :
        aeval (booleanZeroMap (V := V))
          (falsifier (positive j) (Sum.inl (x j) : Sum V V)) =
          falsifier (positive j) (x j) := by
      unfold falsifier
      by_cases hp : positive j = true
      · rw [if_pos hp, map_add, map_one, hX0]
        simp [booleanZeroMap, hp]
      · rw [if_neg hp, hX0]
        simp [booleanZeroMap, hp]
    change aeval (booleanZeroMap (V := V))
      ((X (Sum.inr x₀) : Poly (Sum V V)) *
        ∏ j : Fin r, falsifier (positive j) (Sum.inl (x j) : Sum V V)) = 0
    rw [map_mul, hw0, zero_mul]
  · have hw := hX (Sum.inr x₀)
    have hfactor (j : Fin r) :
        aeval (booleanMap (V := V))
          (falsifier (positive j) (Sum.inl (x j) : Sum V V)) =
          falsifier (positive j) (x j) := by
      unfold falsifier
      by_cases hp : positive j = true
      · rw [if_pos hp, map_add, map_one, hX]
        simp [booleanMap, hp]
      · rw [if_neg hp, hX]
        simp [booleanMap, hp]
    change aeval (booleanMap (V := V))
      ((X (Sum.inr x₀) : Poly (Sum V V)) *
        ∏ j : Fin r, falsifier (positive j) (Sum.inl (x j) : Sum V V)) =
      boolAxiom x₀ * repairProduct positive x
    rw [map_mul, hw, map_prod]
    exact congrArg (fun q : Poly V => boolAxiom x₀ * q)
      (Finset.prod_congr rfl (fun j hj => hfactor j))

abbrev RepairIndex (r : ℕ) := Fin r ⊕ Unit

/-- Any Boolean-only repair of the complementary pair and `r` fresh
distinct signed literals has source degree at least `r+1`. -/
theorem booleanRepair_degree_lower {r : ℕ} (positive : Fin r → Bool)
    (S : Poly (Sum (Option (Fin r)) (Option (Fin r))))
    (hS : IsBooleanRepair
      (boolAxiom none * repairProduct positive (fun j => some j)) S) :
    r + 1 ≤ S.totalDegree := by
  classical
  let projection :
    Sum (Option (Fin r)) (Option (Fin r)) → Poly (Option (RepairIndex r))
    | Sum.inl none => X (some (Sum.inr ()))
    | Sum.inl (some j) => X (some (Sum.inl j))
    | Sum.inr none => X none
    | Sum.inr (some _) => 0
  let zeroY : Option (RepairIndex r) → Poly (RepairIndex r)
    | none => 0
    | some i => X i

  let cubeMap (a : Fin r → F2) :
      Option (RepairIndex r) → Poly Unit
    | none => boolAxiom ()
    | some (Sum.inl j) => C (a j)
    | some (Sum.inr ()) => X ()
  let qMap : Option (RepairIndex r) → Poly (Fin r)
    | none => 0
    | some (Sum.inl j) => X j
    | some (Sum.inr ()) => 0
  let T : Poly (Option (RepairIndex r)) := aeval projection S
  have hzero : aeval zeroY T = 0 := by
    let g : Option (Fin r) → Poly (RepairIndex r)
      | none => X (Sum.inr ())
      | some j => X (Sum.inl j)
    have h := congrArg (aeval g) hS.1
    rw [MvPolynomial.comp_aeval_apply] at h
    have hfun :
        (fun v => aeval g (booleanZeroMap (V := Option (Fin r)) v)) =
          (fun v => aeval zeroY (projection v)) := by
      funext v
      cases v with
      | inl v =>
        cases v with
        | none => simp [g, projection, zeroY, booleanZeroMap]
        | some j => simp [g, projection, zeroY, booleanZeroMap]
      | inr v =>
        cases v with
        | none => simp [g, projection, zeroY, booleanZeroMap]
        | some j => simp [g, projection, zeroY, booleanZeroMap]
    change aeval zeroY (aeval projection S) = 0
    rw [MvPolynomial.comp_aeval_apply, ← hfun]
    exact h
  have hdiv := optionSlot_dvd_of_zero (α := Fin r ⊕ Unit)
    zeroY (by rfl) (by intro i; rfl) T hzero
  obtain ⟨U, hTU⟩ := hdiv
  have hTbound : T.totalDegree ≤ S.totalDegree :=
    totalDegree_aeval_le projection (by
      intro v
      cases v with
      | inl v =>
        cases v with
        | none => simp [projection]
        | some j => simp [projection]
      | inr v =>
        cases v with
        | none => simp [projection]
        | some j => simp [projection]) S

  have hboolAxNe : boolAxiom (x := ()) ≠ 0 := by
    intro h
    have hlt : (X () : Poly Unit).totalDegree <
        ((X () : Poly Unit) ^ 2).totalDegree := by simp
    have hd : (boolAxiom (x := ())).totalDegree = 2 := by
      rw [boolAxiom, MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt hlt]
      simp
    have hz : (boolAxiom (x := ())).totalDegree = 0 := by rw [h]; simp
    omega
  have hAgree : ∀ a : Fin r → F2,
      aeval a (aeval qMap U) = aeval a (repairProduct positive (fun j => j)) := by
    intro a
    let out : Option (Fin r) → Poly Unit
      | none => X ()
      | some j => C (a j)
    have htarget := congrArg (aeval out) hS.2
    rw [MvPolynomial.comp_aeval_apply] at htarget
    have hcomp :
        aeval (cubeMap a) T =
          aeval out (boolAxiom none * repairProduct positive (fun j => some j)) := by
      calc
        aeval (cubeMap a) (aeval projection S) =
            aeval (fun v => aeval (cubeMap a) (projection v)) S :=
          MvPolynomial.comp_aeval_apply _ _ _
        _ = aeval (fun v => aeval out (booleanMap (V := Option (Fin r)) v)) S := by
          apply congrArg (fun f : Sum (Option (Fin r)) (Option (Fin r)) → Poly Unit =>
            aeval f S)
          funext v
          cases v with
          | inl v =>
            cases v with
            | none => simp [projection, cubeMap, out, booleanMap, boolAxiom]
            | some j => simp [projection, cubeMap, out, booleanMap]
          | inr v =>
            cases v with
            | none => simp [projection, cubeMap, out, booleanMap, boolAxiom]
            | some j =>
              have hc : (a j) ^ 2 + a j = 0 := by
                rw [zmodTwo_pow]
                exact f2_add_self _
              have hcC : (C (a j) : Poly Unit) ^ 2 + C (a j) = 0 := by
                calc
                  C (a j) ^ 2 + C (a j) = C ((a j) ^ 2 + a j) := by simp
                  _ = 0 := by rw [hc]; simp
              have hb : aeval out (boolAxiom (some j)) = 0 := by
                simp only [boolAxiom, map_add, map_pow, aeval_X, out]
                exact hcC
              simp [projection, cubeMap, booleanMap, hb]
        _ = aeval out (boolAxiom none * repairProduct positive (fun j => some j)) :=
          htarget

    have hfactor (j : Fin r) :
        aeval out (falsifier (positive j) (some j)) =
          C (aeval a (falsifier (positive j) j)) := by
      by_cases hp : positive j <;>
        simp [falsifier, hp, out, MvPolynomial.aeval_X]
    have htarget' :
        aeval out (boolAxiom none * repairProduct positive (fun j => some j)) =
          boolAxiom () * C (aeval a (repairProduct positive (fun j => j)) : F2) := by
      simp [repairProduct, hfactor, out, boolAxiom]
    have hcancel :
        boolAxiom () * aeval (cubeMap a) U =
          boolAxiom () * C (aeval a (repairProduct positive (fun j => j)) : F2) := by
      calc
        boolAxiom () * aeval (cubeMap a) U =
            aeval (cubeMap a) (X none * U) := by simp [cubeMap]
        _ = aeval (cubeMap a) T := by rw [hTU]
        _ = aeval out (boolAxiom none * repairProduct positive (fun j => some j)) := hcomp
        _ = boolAxiom () *
            C (aeval a (repairProduct positive (fun j => j)) : F2) := htarget'
    have hcancel' := mul_left_cancel₀ hboolAxNe hcancel
    have hEval :
        aeval (fun _ : Unit => (0 : F2)) (aeval (cubeMap a) U) =
          aeval a (aeval qMap U) := by
      calc
        aeval (fun _ : Unit => (0 : F2)) (aeval (cubeMap a) U) =
            aeval (fun i => aeval (fun _ : Unit => (0 : F2)) (cubeMap a i)) U :=
          MvPolynomial.comp_aeval_apply _ _ _
        _ = aeval (fun i => aeval a (qMap i)) U := by
          apply congrArg (fun f : Option (RepairIndex r) → F2 => aeval f U)
          funext i
          cases i with
          | none => simp [cubeMap, qMap, boolAxiom]
          | some i =>
            cases i with
            | inl j => simp [cubeMap, qMap]
            | inr u => cases u; simp [cubeMap, qMap]
        _ = aeval a (aeval qMap U) := by
          rw [← MvPolynomial.comp_aeval_apply]
    rw [← hEval, hcancel']
    simp
  let q : Poly (Fin r) := aeval qMap U
  have hq_nonzero : q ≠ 0 := by
    intro hq0
    have h := hAgree (fun j => bitValue (positive j))
    change aeval (fun j => bitValue (positive j)) q =
      aeval (fun j => bitValue (positive j))
        (repairProduct positive (fun j => j)) at h
    rw [hq0] at h
    have hprod :
        aeval (fun j : Fin r => bitValue (positive j))
          (repairProduct positive (fun j => j)) = 1 := by
      unfold repairProduct
      rw [map_prod]
      apply Finset.prod_eq_one
      intro j hj
      by_cases hp : positive j <;>
        simp [falsifier, bitValue, hp]
    rw [hprod] at h
    simp at h
  have hU : U ≠ 0 := by
    intro hu
    apply hq_nonzero
    simp [q, hu]
  have hUbound : U.totalDegree + 1 ≤ T.totalDegree := by
    have hTU' : T = U * X none := by
      rw [hTU, mul_comm]
    have hdegree := totalDegree_mul_variable U none hU
    rw [hTU', hdegree]
  have hAgreeQ : ∀ a : Fin r → F2,
      aeval a q = aeval a (repairProduct positive (fun j => j)) := by
    intro a
    simpa [q] using hAgree a
  have hqbound := booleanAgreement_degree_lower positive q hAgreeQ
  have hqDegree : q.totalDegree ≤ U.totalDegree := by
    simpa [q] using totalDegree_aeval_le qMap (by
      intro i
      cases i with
      | none => simp [qMap]
      | some i =>
        cases i with
        | inl j => simp [qMap, MvPolynomial.totalDegree_X]
        | inr u => cases u; simp [qMap]) U
  omega

/-- The repair witness has degree `r+1`: the complementary-pair slot and
all `r` remaining literal factors contribute one each. -/
theorem repairCandidate_totalDegree {r : ℕ} (x₀ : V)
    (positive : Fin r → Bool) (x : Fin r → V) :
    (repairCandidate x₀ positive x).totalDegree = r + 1 := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hf (j : Fin r) :
      falsifier (positive j) (Sum.inl (x j) : Sum V V) ≠ 0 := by
    intro h
    have hd := congrArg (fun p : Poly (Sum V V) => p.totalDegree) h
    rw [falsifier_totalDegree] at hd
    simp at hd
  have hprod (s : Finset (Fin r)) :
      (∏ j ∈ s, falsifier (positive j)
        (Sum.inl (x j) : Sum V V)).totalDegree = s.card := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      have hs :
          (∏ i ∈ s, falsifier (positive i)
            (Sum.inl (x i) : Sum V V)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun i hi => hf i)
      rw [Finset.prod_insert hj,
        MvPolynomial.totalDegree_mul_of_isDomain (hf j) hs, ih,
        falsifier_totalDegree]
      rw [Finset.card_insert_of_notMem hj]
      omega
  have hslot :
      ((X (Sum.inr x₀) : Poly (Sum V V)).totalDegree) = 1 := by
    simp [MvPolynomial.totalDegree_X]
  have hprodNZ :
      (∏ j : Fin r, falsifier (positive j)
        (Sum.inl (x j) : Sum V V)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j hj => hf j)
  have hslotNZ :
      (X (Sum.inr x₀) : Poly (Sum V V)) ≠ 0 := X_ne_zero _
  unfold repairCandidate
  rw [MvPolynomial.totalDegree_mul_of_isDomain hslotNZ hprodNZ,
    hslot, hprod (Finset.univ : Finset (Fin r))]
  simp [Nat.add_comm]


theorem boolAxiom_ne_zero (x : V) : boolAxiom x ≠ 0 := by
  intro h
  have hlt : (X x : Poly V).totalDegree < ((X x : Poly V) ^ 2).totalDegree := by
    simp
  have hd : (boolAxiom x).totalDegree = 2 := by
    rw [boolAxiom, MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt hlt]
    simp
  have hzero : (boolAxiom x).totalDegree = 0 := by rw [h]; simp
  omega

/-- The one-pair tautological repair has exact source degree `r+1` for every
`r ≥ 0`; this records the explicit valid witness and the bound for all
unrestricted source polynomials. -/
theorem repair_exact {r : ℕ} (positive : Fin r → Bool) :
    ∃ S : Poly (Sum (Option (Fin r)) (Option (Fin r))),
      IsBooleanRepair
        (boolAxiom none * repairProduct positive (fun j => some j)) S ∧
      S.totalDegree = r + 1 ∧
      ∀ T, IsBooleanRepair
        (boolAxiom none * repairProduct positive (fun j => some j)) T →
        r + 1 ≤ T.totalDegree := by
  let S : Poly (Sum (Option (Fin r)) (Option (Fin r))) :=
    repairCandidate none positive (fun j => some j)
  have hS : IsBooleanRepair
      (boolAxiom none * repairProduct positive (fun j => some j)) S := by
    simpa [S, repairCandidate] using
      (repairCandidate_isRepair (V := Option (Fin r)) none positive
        (fun j => some j))
  refine ⟨S, hS, ?_, ?_⟩
  · simpa [S] using repairCandidate_totalDegree
      (x₀ := none) positive (fun j => some j)
  · intro T hT
    exact booleanRepair_degree_lower positive T hT

/-- The complementary-pair edge case has exact minimum degree one. -/
theorem repair_zero_exact (x₀ : V) :
    ∃ S : Poly (Sum V V), IsBooleanRepair (boolAxiom x₀) S ∧
      S.totalDegree = 1 ∧
      ∀ T, IsBooleanRepair (boolAxiom x₀) T → 1 ≤ T.totalDegree := by
  let S : Poly (Sum V V) := X (Sum.inr x₀)
  have hS : IsBooleanRepair (boolAxiom x₀) S := by
    simpa [S, repairProduct, repairCandidate] using
      (repairCandidate_isRepair (V := V) x₀ (fun j : Fin 0 => Bool.false)
        (fun j => Fin.elim0 j))
  refine ⟨S, hS, ?_, ?_⟩
  · simp [S, MvPolynomial.totalDegree_X]
  · intro T hT
    exact booleanRepair_nonzero_degree _ T hT (boolAxiom_ne_zero x₀)

end

#print axioms P06ClauseWeakening.weakeningLift_degree_lower
#print axioms P06ClauseWeakening.weakening_exact
#print axioms P06ClauseWeakening.weakeningCandidate_fresh_totalDegree
#print axioms P06ClauseWeakening.booleanAgreement_degree_lower
#print axioms P06ClauseWeakening.falsifierProduct_totalDegree
#print axioms P06ClauseWeakening.totalDegree_aeval_le
#print axioms P06ClauseWeakening.totalDegree_mul_variable
#print axioms P06ClauseWeakening.degree_drop_eval_one
#print axioms P06ClauseWeakening.clauseSlot_dvd_of_zero
#print axioms P06ClauseWeakening.clauseSlot_quotient
#print axioms P06ClauseWeakening.clauseLift_nonzero_degree
#print axioms P06ClauseWeakening.weakening_zero_exact
#print axioms P06ClauseWeakening.weakeningCandidate_isLift
#print axioms P06ClauseWeakening.booleanRepair_nonzero_degree
#print axioms P06ClauseWeakening.booleanRepair_degree_lower
#print axioms P06ClauseWeakening.repair_exact
#print axioms P06ClauseWeakening.repair_zero_exact
#print axioms P06ClauseWeakening.repairCandidate_isRepair
#print axioms P06ClauseWeakening.repairCandidate_totalDegree

end P06ClauseWeakening

theorem solution : Definitions.Def_P06WeakeningRepair.WeakeningExactStatement := by
  intro m k oldPositive newPositive
  exact P06ClauseWeakening.weakening_exact oldPositive newPositive

#print axioms solution
