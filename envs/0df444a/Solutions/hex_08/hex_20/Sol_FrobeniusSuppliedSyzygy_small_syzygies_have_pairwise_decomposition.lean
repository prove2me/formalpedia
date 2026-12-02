-- Prove2me | solution 1 for FrobeniusSuppliedSyzygy.small_syzygies_have_pairwise_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-01T09:50:00.241223+00:00
-- url     : https://prove2.me/submissions/9f06e2c7-29d8-48e3-8891-03ce738243da

import Definitions.hex_b2.hex_7a.Def_Def_FrobeniusSuppliedSyzygy
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.CharP.Lemmas

-- Source module: SyzygyPrefix
noncomputable section
namespace FrobeniusSuppliedSyzygy

/-- Square precisely the variables lying before the given cut. -/
def prefixFrobenius {n : ℕ} (cut : ℕ) : Poly n →ₐ[F2] Poly n :=
  MvPolynomial.aeval (fun j : Fin n =>
    if j.val < cut then (MvPolynomial.X j : Poly n) ^ 2 else MvPolynomial.X j)

@[simp] theorem prefixFrobenius_X {n : ℕ} (cut : ℕ) (j : Fin n) :
    prefixFrobenius cut (MvPolynomial.X j) =
      if j.val < cut then (MvPolynomial.X j : Poly n) ^ 2 else MvPolynomial.X j := by
  simp [prefixFrobenius]

@[simp] theorem prefixFrobenius_C {n : ℕ} (cut : ℕ) (c : F2) :
    prefixFrobenius (n := n) cut (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [prefixFrobenius]

@[simp] theorem prefixFrobenius_zero {n : ℕ} (p : Poly n) : prefixFrobenius 0 p = p := by
  have h : prefixFrobenius (n := n) 0 = AlgHom.id F2 (Poly n) := by
    ext j
    simp
  rw [h]
  rfl

end FrobeniusSuppliedSyzygy

-- Source module: SyzygyDelta
noncomputable section

open scoped BigOperators

namespace FrobeniusSuppliedSyzygy

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem delta_C {n : ℕ} (i : Fin n) (c : F2) :
    delta i (MvPolynomial.C c) = 0 := by
  classical
  simp only [delta, MvPolynomial.support_C]
  split_ifs with hc
  · simp
  · simp [deltaMonomial]

/-- The divided difference of a variable is the corresponding Kronecker delta. -/
theorem delta_X {n : ℕ} (i j : Fin n) :
    delta i (MvPolynomial.X j) = if j = i then 1 else 0 := by
  classical
  simp only [delta, MvPolynomial.support_X, Finset.sum_singleton]
  by_cases h : j = i <;> simp [deltaMonomial, h, Finsupp.single_apply]

theorem booleanGenerator_degree {n : ℕ} (i : Fin n) :
    (booleanGenerator i).totalDegree = 2 := by
  have h : ((MvPolynomial.X i : Poly n) ^ 2).totalDegree = 2 := by
    rw [pow_two, MvPolynomial.totalDegree_mul_of_isDomain
      (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _), MvPolynomial.totalDegree_X]
  unfold booleanGenerator
  rwa [MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt (by
    rw [h, MvPolynomial.totalDegree_X]; decide)]

theorem booleanGenerator_nonzero {n : ℕ} (i : Fin n) : booleanGenerator i ≠ 0 := by
  intro h
  have hdeg := booleanGenerator_degree i
  rw [h, MvPolynomial.totalDegree_zero] at hdeg
  omega

private theorem monomial_sum_single {n : ℕ} (s : Finset (Fin n)) (w : Fin n → ℕ) :
    (MvPolynomial.monomial (∑ j ∈ s, Finsupp.single j (w j)) 1 : Poly n) =
      ∏ j ∈ s, (MvPolynomial.X j) ^ w j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj, MvPolynomial.monomial_single_add, ih]

private def commonMonomial {n : ℕ} (i : Fin n) (m : Fin n →₀ ℕ) : Poly n :=
  ∏ j ∈ m.support.erase i, (MvPolynomial.X j) ^ (if j.val < i.val then 2 * m j else m j)

private theorem deltaMonomial_split {n : ℕ} (i : Fin n) (m : Fin n →₀ ℕ) :
    deltaMonomial i m =
      commonMonomial i m * ∑ k ∈ Finset.range (m i), (MvPolynomial.X i) ^ (m i - 1 + k) := by
  classical
  rw [deltaMonomial, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hmi : i ∈ m.support := Finsupp.mem_support_iff.mpr (by
    have := Finset.mem_range.mp hk
    omega)
  let w (j : Fin n) := if j.val < i.val then 2 * m j else if j = i then m j - 1 + k else m j
  change (MvPolynomial.monomial (∑ j ∈ m.support, Finsupp.single j (w j)) 1 : Poly n) = _
  rw [monomial_sum_single, ← Finset.prod_erase_mul m.support
    (fun j => (MvPolynomial.X j : Poly n) ^ w j) hmi]
  have hprod : (∏ j ∈ m.support.erase i, (MvPolynomial.X j : Poly n) ^ w j) = commonMonomial i m := by
    unfold commonMonomial
    apply Finset.prod_congr rfl
    intro j hj
    simp [w, (Finset.mem_erase.mp hj).1]
  rw [hprod]
  simp [w]

private theorem prefixMonomial_split {n : ℕ} (i : Fin n) (m : Fin n →₀ ℕ)
    (c : F2) (cut : ℕ) (hl : i.val ≤ cut) (hu : cut ≤ i.val + 1) :
    prefixFrobenius cut (MvPolynomial.monomial m c) =
      MvPolynomial.C c * (commonMonomial i m *
        (MvPolynomial.X i) ^ (if i.val < cut then 2 * m i else m i)) := by
  classical
  unfold prefixFrobenius
  rw [MvPolynomial.aeval_monomial]
  change MvPolynomial.C c * (∏ j ∈ m.support,
    (if j.val < cut then (MvPolynomial.X j : Poly n) ^ 2 else MvPolynomial.X j) ^ m j) = _
  congr 1
  let w (j : Fin n) : Poly n :=
    (if j.val < cut then (MvPolynomial.X j : Poly n) ^ 2 else MvPolynomial.X j) ^ m j
  change (∏ j ∈ m.support, w j) = _
  have help (j : Fin n) : w j = (MvPolynomial.X j) ^
      (if j.val < cut then 2 * m j else m j) := by
    by_cases h : j.val < cut <;> simp [w, h, ← pow_mul]
  have hp : (∏ j ∈ m.support.erase i, w j) = commonMonomial i m := by
    unfold commonMonomial
    apply Finset.prod_congr rfl
    intro j hj
    have hjne : j.val ≠ i.val := fun he => (Finset.mem_erase.mp hj).1 (Fin.ext he)
    have hl' : j.val < cut ↔ j.val < i.val := by omega
    rw [help, if_congr hl' rfl rfl]
  by_cases hmem : i ∈ m.support
  · rw [← Finset.prod_erase_mul m.support w hmem, hp, help]
  · have hzero : m i = 0 := by by_contra h; exact hmem (Finsupp.mem_support_iff.mpr h)
    rw [Finset.erase_eq_of_notMem hmem] at hp
    simp [hp, hzero]

private theorem geometric_char_two {n : ℕ} (x : Poly n) (e : ℕ) :
    (x + 1) * (∑ k ∈ Finset.range e, x ^ k) = x ^ e + 1 := by
  induction e with
  | zero => simp [CharTwo.add_self_eq_zero]
  | succ e ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    calc
      x ^ e + 1 + (x + 1) * x ^ e = x ^ e * x + 1 + (x ^ e + x ^ e) := by ring
      _ = x ^ e * x + 1 := by rw [CharTwo.add_self_eq_zero, add_zero]

private theorem geometric_shifted {n : ℕ} (x : Poly n) (e : ℕ) :
    (x ^ 2 + x) * (∑ k ∈ Finset.range e, x ^ (e - 1 + k)) = x ^ (2 * e) + x ^ e := by
  by_cases h : e = 0
  · subst e; simp [CharTwo.add_self_eq_zero]
  · have he : e - 1 + 1 = e := by omega
    have hpow : x ^ (e - 1) * x = x ^ e := by rw [← pow_succ, he]
    simp only [pow_add, ← Finset.mul_sum]
    calc
      (x ^ 2 + x) * (x ^ (e - 1) * ∑ k ∈ Finset.range e, x ^ k) =
          (x ^ (e - 1) * x) * ((x + 1) * ∑ k ∈ Finset.range e, x ^ k) := by ring
      _ = x ^ (2 * e) + x ^ e := by
        rw [hpow, geometric_char_two, two_mul, pow_add, mul_add, mul_one]

private theorem generator_deltaMonomial {n : ℕ} (i : Fin n) (m : Fin n →₀ ℕ)
    (c : F2) :
    booleanGenerator i * (MvPolynomial.C c * deltaMonomial i m) =
      prefixFrobenius (i.val + 1) (MvPolynomial.monomial m c) +
      prefixFrobenius i.val (MvPolynomial.monomial m c) := by
  rw [deltaMonomial_split, prefixMonomial_split i m c (i.val + 1) (by omega) le_rfl,
    prefixMonomial_split i m c i.val le_rfl (by omega)]
  rw [if_pos (by omega : i.val < i.val + 1), if_neg (Nat.lt_irrefl _)]
  calc
    _ = MvPolynomial.C c * (commonMonomial i m *
          ((MvPolynomial.X i ^ 2 + MvPolynomial.X i) *
            ∑ k ∈ Finset.range (m i), (MvPolynomial.X i) ^ (m i - 1 + k))) := by
      unfold booleanGenerator; ring
    _ = _ := by rw [geometric_shifted]; ring

/-- The original support sum is the exact divided difference of two cuts. -/
theorem generator_delta {n : ℕ} (i : Fin n) (p : Poly n) :
    booleanGenerator i * delta i p = prefixFrobenius (i.val + 1) p + prefixFrobenius i.val p := by
  have hmap (k : ℕ) : prefixFrobenius k p =
      ∑ m ∈ p.support, prefixFrobenius k (MvPolynomial.monomial m (p.coeff m)) := by
    conv_lhs => rw [p.as_sum]
    rw [map_sum]
  rw [delta, Finset.mul_sum, hmap (i.val + 1), hmap i.val, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun m _ => generator_deltaMonomial i m (p.coeff m))

theorem delta_add {n : ℕ} (i : Fin n) (p q : Poly n) :
    delta i (p + q) = delta i p + delta i q := by
  apply mul_left_cancel₀ (booleanGenerator_nonzero i)
  rw [mul_add, generator_delta, generator_delta, generator_delta]
  simp only [map_add]
  ring

theorem delta_mul {n : ℕ} (i : Fin n) (p q : Poly n) :
    delta i (p * q) = prefixFrobenius (i.val + 1) q * delta i p +
      prefixFrobenius i.val p * delta i q := by
  apply mul_left_cancel₀ (booleanGenerator_nonzero i)
  rw [generator_delta, mul_add]
  have hp := generator_delta i p
  have hq := generator_delta i q
  rw [mul_left_comm (booleanGenerator i), hp,
    mul_left_comm (booleanGenerator i), hq]
  simp only [map_mul]
  calc
    _ = (prefixFrobenius (i.val + 1) p * prefixFrobenius (i.val + 1) q +
          prefixFrobenius i.val p * prefixFrobenius i.val q) +
        (prefixFrobenius i.val p * prefixFrobenius (i.val + 1) q +
          prefixFrobenius i.val p * prefixFrobenius (i.val + 1) q) := by
      rw [CharTwo.add_self_eq_zero, add_zero]
    _ = _ := by ring

end FrobeniusSuppliedSyzygy

-- Source module: SyzygyBounds
noncomputable section
open scoped BigOperators
namespace FrobeniusSuppliedSyzygy

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem prefixVariable_degree {n : ℕ} (cut : ℕ) (j : Fin n) :
    (prefixFrobenius cut (MvPolynomial.X j)).totalDegree ≤ 2 := by
  rw [prefixFrobenius_X]
  split
  · exact (MvPolynomial.totalDegree_pow _ 2).trans (by simp)
  · simp

private theorem prefixFrobenius_degree {n : ℕ} (cut : ℕ) (p : Poly n) (T : ℕ)
    (hp : p.totalDegree ≤ T) : (prefixFrobenius cut p).totalDegree ≤ 2 * T := by
  have hphi : prefixFrobenius cut p =
      ∑ e ∈ p.support, prefixFrobenius cut (MvPolynomial.monomial e (p.coeff e)) := by
    conv_lhs => rw [p.as_sum]
    rw [map_sum]
  rw [hphi]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro e he
  rw [prefixFrobenius, MvPolynomial.aeval_monomial]
  apply (MvPolynomial.totalDegree_mul _ _).trans
  change (MvPolynomial.C (p.coeff e) : Poly n).totalDegree +
    (∏ j ∈ e.support, (if j.val < cut then (MvPolynomial.X j : Poly n) ^ 2 else MvPolynomial.X j) ^ e j).totalDegree ≤ 2 * T
  rw [MvPolynomial.totalDegree_C, zero_add]
  simp only [← prefixFrobenius_X]
  calc
    _ ≤ ∑ j ∈ e.support, ((prefixFrobenius cut (MvPolynomial.X j)) ^ e j).totalDegree :=
      MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ ∑ j ∈ e.support, 2 * e j := by
      apply Finset.sum_le_sum
      intro j _
      exact (MvPolynomial.totalDegree_pow _ _).trans (by
        rw [Nat.mul_comm 2]
        exact Nat.mul_le_mul_left _ (prefixVariable_degree cut j))
    _ = 2 * (e.sum fun _ a => a) := by rw [Finsupp.sum, Finset.mul_sum]
    _ ≤ 2 * T := Nat.mul_le_mul_left _ ((MvPolynomial.le_totalDegree he).trans hp)

private theorem nonzero_delta_degree {n : ℕ} (i : Fin n) (p : Poly n) (T : ℕ)
    (hp : p.totalDegree ≤ T) (hδ : delta i p ≠ 0) :
    2 + (delta i p).totalDegree ≤ 2 * T := by
  calc
    _ = (booleanGenerator i * delta i p).totalDegree := by
      rw [MvPolynomial.totalDegree_mul_of_isDomain (booleanGenerator_nonzero i) hδ,
        booleanGenerator_degree]
    _ ≤ _ := by
      rw [generator_delta]
      exact (MvPolynomial.totalDegree_add _ _).trans
        (max_le (prefixFrobenius_degree _ _ _ hp) (prefixFrobenius_degree _ _ _ hp))

private theorem delta_degree_bound {n : ℕ} (i : Fin n) (p : Poly n) (T : ℕ)
    (hp : p.totalDegree ≤ T) : (delta i p).totalDegree ≤ 2 * T := by
  by_cases hδ : delta i p = 0
  · simp [hδ]
  · have h := nonzero_delta_degree i p T hp hδ
    omega

private theorem generator_mul_delta_bound {n : ℕ} (i j : Fin n) (p : Poly n) (T : ℕ)
    (hp : p.totalDegree ≤ T) : (booleanGenerator i * delta j p).totalDegree ≤ 2 * T := by
  by_cases hδ : delta j p = 0
  · simp [hδ]
  · apply (MvPolynomial.totalDegree_mul _ _).trans
    rw [booleanGenerator_degree]
    exact nonzero_delta_degree j p T hp hδ

theorem pairwiseEntry_degree {n T : ℕ} (D : SharedDAG n)
    (hS : ∀ i, (evalOutput D i).totalDegree ≤ T) (i j : Fin n) :
    (pairwiseEntry D i j).totalDegree ≤ 2 * T := by
  have hprod : (evalOutput D i * evalOutput D j).totalDegree ≤ 2 * T := by
    apply (MvPolynomial.totalDegree_mul _ _).trans
    rw [two_mul]
    exact Nat.add_le_add (hS i) (hS j)
  have add_le {p q : Poly n} (hp : p.totalDegree ≤ 2 * T) (hq : q.totalDegree ≤ 2 * T) :
      (p + q).totalDegree ≤ 2 * T :=
    (MvPolynomial.totalDegree_add _ _).trans (max_le hp hq)
  by_cases he : i = j
  · simp [pairwiseEntry, he]
  · by_cases ht : i.val < j.val
    · simp only [pairwiseEntry, if_neg he, if_pos ht]
      exact add_le (add_le hprod (generator_mul_delta_bound i j _ T (hS i)))
        (delta_degree_bound i _ T (hS j))
    · simp only [pairwiseEntry, if_neg he, if_neg ht]
      exact add_le (add_le hprod (generator_mul_delta_bound j i _ T (hS j)))
        (delta_degree_bound j _ T (hS i))

end FrobeniusSuppliedSyzygy

-- Source module: SyzygyDAG
noncomputable section
namespace FrobeniusSuppliedSyzygy

/-! Degenerate instances of the pairwise output construction. -/

/-- With no outputs, the source DAG itself is the required witness. -/
theorem pairwise_dag_exists_zero (D : SharedDAG 0) :
    ∃ (E : SharedDAG 0) (kout : Fin 0 → Fin 0 → Fin E.gateCount),
      E.gateCount ≤ D.gateCount + 1 * (0 * (D.gateCount + 1) + 0 * 0) ∧
      (∀ i j, E.values (kout i j) = pairwiseEntry D i j) := by
  refine ⟨D, fun i => Fin.elim0 i, ?_, ?_⟩
  · simp
  · intro i
    exact Fin.elim0 i

/- Each new reference is allocated in one of four finite index sets.
Ranks need not be injective; independent cuts deliberately share ranks. -/
private abbrev PairLayout (n g : ℕ) :=
  Fin g ⊕ ((Fin n × Fin g) ⊕ ((Fin n × Fin g × Fin 3) ⊕
    ((Fin n × Fin 3) ⊕ (Fin n × Fin n × Fin 4))))

private abbrev oldTag {n g : ℕ} (a : Fin g) : PairLayout n g := .inl a
private abbrev phiTag {n g : ℕ} (i : Fin n) (a : Fin g) : PairLayout n g :=
  .inr (.inl (i, a))
private abbrev deltaTag {n g : ℕ} (i : Fin n) (a : Fin g) (s : Fin 3) : PairLayout n g :=
  .inr (.inr (.inl (i, a, s)))
private abbrev bTag {n g : ℕ} (i : Fin n) (s : Fin 3) : PairLayout n g :=
  .inr (.inr (.inr (.inl (i, s))))
private abbrev kTag {n g : ℕ} (i j : Fin n) (s : Fin 4) : PairLayout n g :=
  .inr (.inr (.inr (.inr (i, j, s))))

private def earlierCut {n g : ℕ} (i : Fin n) (a : Fin g) : PairLayout n g :=
  if h : i.val = 0 then oldTag a else phiTag ⟨i.val - 1, by omega⟩ a

private def orderedPair {n : ℕ} (i j : Fin n) : Fin n × Fin n :=
  if i.val < j.val then (i, j) else (j, i)

private theorem pairLayout_card (n g : ℕ) :
    Fintype.card (PairLayout n g) = g + n * g + 3 * (n * g) + 3 * n + 4 * (n * n) := by
  simp [PairLayout]
  ring

private def pairRank {n : ℕ} (D : SharedDAG n) : PairLayout n D.gateCount → ℕ
  | .inl a => D.rank a
  | .inr (.inl (_, a)) => D.gateCount + D.rank a
  | .inr (.inr (.inl (_, a, s))) => 2 * D.gateCount + 3 * D.rank a + s.val
  | .inr (.inr (.inr (.inl (_, s)))) => 5 * D.gateCount + s.val
  | .inr (.inr (.inr (.inr (_, _, s)))) => 5 * D.gateCount + 3 + s.val

private theorem pairRank_bound {n : ℕ} (D : SharedDAG n) (hn : 0 < n)
    (v : PairLayout n D.gateCount) : pairRank D v < Fintype.card (PairLayout n D.gateCount) := by
  have hg : D.gateCount ≤ n * D.gateCount := by
    simpa using Nat.mul_le_mul_right D.gateCount (show 1 ≤ n by omega)
  have hnn : 0 < n * n := Nat.mul_pos hn hn
  rw [pairLayout_card]
  rcases v with a | ⟨i, a⟩ | ⟨i, a, s⟩ | ⟨i, s⟩ | ⟨i, j, s⟩
  · have h := D.rank_lt a; simp only [pairRank]; omega
  · have h := D.rank_lt a; simp only [pairRank]; omega
  · have h := D.rank_lt a; have hs := s.isLt
    simp only [pairRank]; omega
  · have hs := s.isLt; simp only [pairRank]; omega
  · have hs := s.isLt; simp only [pairRank]; omega

private theorem earlierCut_rank {n : ℕ} (D : SharedDAG n) (i : Fin n) (a : Fin D.gateCount) :
    pairRank D (earlierCut i a) < 2 * D.gateCount := by
  have h := D.rank_lt a
  unfold earlierCut
  split <;> simp only [pairRank] <;> omega

private def pairNodes {n : ℕ} (D : SharedDAG n)
    (enc : PairLayout n D.gateCount ≃ Fin (Fintype.card (PairLayout n D.gateCount))) :
    PairLayout n D.gateCount → DAGNode n (Fintype.card (PairLayout n D.gateCount))
  | .inl a =>
    match D.gates a with
    | .constant c => .constant c
    | .variable j => .variable j
    | .add l r => .add (enc (oldTag l)) (enc (oldTag r))
    | .multiply l r => .multiply (enc (oldTag l)) (enc (oldTag r))
  | .inr (.inl (i, a)) =>
    match D.gates a with
    | .constant c => .constant c
    | .variable j => if j.val ≤ i.val then .multiply (enc (oldTag a)) (enc (oldTag a))
        else .variable j
    | .add l r => .add (enc (phiTag i l)) (enc (phiTag i r))
    | .multiply l r => .multiply (enc (phiTag i l)) (enc (phiTag i r))
  | .inr (.inr (.inl (i, a, s))) =>
    match D.gates a with
    | .constant _ => .constant 0
    | .variable j => .constant (if s = 2 ∧ j = i then 1 else 0)
    | .add l r => if s = 2 then .add (enc (deltaTag i l 2)) (enc (deltaTag i r 2))
        else .constant 0
    | .multiply l r =>
      if s = 0 then .multiply (enc (phiTag i r)) (enc (deltaTag i l 2))
      else if s = 1 then .multiply (enc (earlierCut i l)) (enc (deltaTag i r 2))
      else .add (enc (deltaTag i a 0)) (enc (deltaTag i a 1))
  | .inr (.inr (.inr (.inl (i, s)))) =>
    if s = 0 then .variable i
    else if s = 1 then .multiply (enc (bTag i 0)) (enc (bTag i 0))
    else .add (enc (bTag i 1)) (enc (bTag i 0))
  | .inr (.inr (.inr (.inr (i, j, s)))) =>
    if i = j then .constant 0 else
      let l := (orderedPair i j).1
      let r := (orderedPair i j).2
      if s = 0 then .multiply (enc (oldTag (D.outputs l))) (enc (oldTag (D.outputs r)))
      else if s = 1 then .multiply (enc (bTag l 2)) (enc (deltaTag r (D.outputs l) 2))
      else if s = 2 then .add (enc (kTag i j 0)) (enc (kTag i j 1))
      else .add (enc (kTag i j 2)) (enc (deltaTag l (D.outputs r) 2))

private def pairValues {n : ℕ} (D : SharedDAG n) : PairLayout n D.gateCount → Poly n
  | .inl a => D.values a
  | .inr (.inl (i, a)) => prefixFrobenius (i.val + 1) (D.values a)
  | .inr (.inr (.inl (i, a, s))) =>
    if s = 2 then delta i (D.values a) else
      match D.gates a with
      | .multiply l r =>
        if s = 0 then prefixFrobenius (i.val + 1) (D.values r) * delta i (D.values l)
        else prefixFrobenius i.val (D.values l) * delta i (D.values r)
      | _ => 0
  | .inr (.inr (.inr (.inl (i, s)))) =>
    if s = 0 then MvPolynomial.X i
    else if s = 1 then MvPolynomial.X i ^ 2
    else booleanGenerator i
  | .inr (.inr (.inr (.inr (i, j, s)))) =>
    if i = j then 0 else
      let l := (orderedPair i j).1
      let r := (orderedPair i j).2
      let a := evalOutput D l * evalOutput D r
      let b := booleanGenerator l * delta r (evalOutput D l)
      if s = 0 then a else if s = 1 then b else if s = 2 then a + b
      else a + b + delta l (evalOutput D r)

private theorem earlierCut_value {n : ℕ} (D : SharedDAG n) (i : Fin n) (a : Fin D.gateCount) :
    pairValues D (earlierCut i a) = prefixFrobenius i.val (D.values a) := by
  unfold earlierCut
  split
  · rename_i h
    simp [pairValues, h]
  · rename_i h
    have hv : i.val - 1 + 1 = i.val := by omega
    simp [pairValues, hv]

private theorem pairTopological {n : ℕ} (D : SharedDAG n)
    (enc : PairLayout n D.gateCount ≃ Fin (Fintype.card (PairLayout n D.gateCount)))
    (v : PairLayout n D.gateCount) :
    match pairNodes D enc v with
    | .add l r | .multiply l r =>
      pairRank D (enc.symm l) < pairRank D v ∧ pairRank D (enc.symm r) < pairRank D v
    | _ => True := by
  rcases v with a | ⟨i, a⟩ | ⟨i, a, s⟩ | ⟨i, s⟩ | ⟨i, j, s⟩
  · have h := D.topological a
    cases ha : D.gates a <;> simpa [pairNodes, pairRank, ha] using h
  · have h := D.topological a
    have hsize := D.rank_lt a
    cases ha : D.gates a with
    | constant c => simp [pairNodes, ha]
    | «variable» j =>
      by_cases hj : j.val ≤ i.val <;> simp [pairNodes, pairRank, ha, hj] <;> omega
    | add l r =>
      simp only [ha] at h
      simp [pairNodes, pairRank, ha, h]
    | multiply l r =>
      simp only [ha] at h
      simp [pairNodes, pairRank, ha, h]
  · have h := D.topological a
    cases ha : D.gates a with
    | constant c => simp [pairNodes, ha]
    | «variable» j => simp [pairNodes, ha]
    | add l r =>
      simp only [ha] at h
      fin_cases s <;> simp [pairNodes, pairRank, ha] <;> omega
    | multiply l r =>
      simp only [ha] at h
      have hp := D.rank_lt r
      have he := earlierCut_rank D i l
      simp only [pairRank] at he
      fin_cases s <;> simp [pairNodes, pairRank, ha] <;> omega
  · fin_cases s <;> simp [pairNodes, pairRank]
  · by_cases he : i = j
    · simp [pairNodes, he]
    · have hl := D.rank_lt (D.outputs (orderedPair i j).1)
      have hr := D.rank_lt (D.outputs (orderedPair i j).2)
      fin_cases s <;> simp [pairNodes, pairRank, he] <;> omega

private theorem pairSemantics {n : ℕ} (D : SharedDAG n)
    (enc : PairLayout n D.gateCount ≃ Fin (Fintype.card (PairLayout n D.gateCount)))
    (v : PairLayout n D.gateCount) :
    pairValues D v = match pairNodes D enc v with
      | .constant c => MvPolynomial.C c
      | .variable j => MvPolynomial.X j
      | .add l r => pairValues D (enc.symm l) + pairValues D (enc.symm r)
      | .multiply l r => pairValues D (enc.symm l) * pairValues D (enc.symm r) := by
  rcases v with a | ⟨i, a⟩ | ⟨i, a, s⟩ | ⟨i, s⟩ | ⟨i, j, s⟩
  · have h := D.semantics a
    cases ha : D.gates a <;> simpa [pairValues, pairNodes, ha] using h
  · have h := D.semantics a
    cases ha : D.gates a with
    | constant c =>
      simp only [ha] at h
      simp [pairValues, pairNodes, ha, h]
    | «variable» j =>
      simp only [ha] at h
      by_cases hj : j.val ≤ i.val
      · have hj' : j.val < i.val + 1 := by omega
        simp [pairValues, pairNodes, ha, h, hj, hj', pow_two]
      · have hj' : ¬j.val < i.val + 1 := by omega
        simp [pairValues, pairNodes, ha, h, hj, hj']
    | add l r =>
      simp only [ha] at h
      simp [pairValues, pairNodes, ha, h, map_add]
    | multiply l r =>
      simp only [ha] at h
      simp [pairValues, pairNodes, ha, h, map_mul]
  · have h := D.semantics a
    cases ha : D.gates a with
    | constant c =>
      simp only [ha] at h
      fin_cases s <;> simp [pairValues, pairNodes, ha, h, delta_C]
    | «variable» j =>
      simp only [ha] at h
      fin_cases s <;> simp [pairValues, pairNodes, ha, h, delta_X]
    | add l r =>
      simp only [ha] at h
      fin_cases s <;> simp [pairValues, pairNodes, ha, h, delta_add]
    | multiply l r =>
      simp only [ha] at h
      have hc := earlierCut_value D i l
      simp only [pairValues] at hc
      fin_cases s <;> simp [pairValues, pairNodes, ha, h, delta_mul, ← hc]
  · fin_cases s <;> simp [pairValues, pairNodes, booleanGenerator, pow_two]
  · by_cases he : i = j <;>
      fin_cases s <;> simp [pairValues, pairNodes, he, evalOutput]

private theorem pairOutput_eq {n : ℕ} (D : SharedDAG n) (i j : Fin n) :
    pairValues D (kTag i j 3) = pairwiseEntry D i j := by
  by_cases he : i = j
  · simp [pairValues, pairwiseEntry, he]
  · by_cases ht : i.val < j.val
    · simp [pairValues, pairwiseEntry, orderedPair, he, ht]
    · simp [pairValues, pairwiseEntry, orderedPair, he, ht,
        mul_comm (evalOutput D j) (evalOutput D i)]

/-- Extend the supplied graph with all ordered pair outputs and prove actual costs. -/
theorem pairwise_dag_exists {n : ℕ} (D : SharedDAG n) :
    ∃ (E : SharedDAG n) (kout : Fin n → Fin n → Fin E.gateCount),
      E.gateCount ≤ D.gateCount + 4 * (n * (D.gateCount + 1) + n * n) ∧
      (∀ i j, E.values (kout i j) = pairwiseEntry D i j) := by
  by_cases hn : n = 0
  · subst n
    obtain ⟨E, kout, hcost, hval⟩ := pairwise_dag_exists_zero D
    exact ⟨E, kout, by simpa using hcost, hval⟩
  let enc := Fintype.equivFin (PairLayout n D.gateCount)
  let E : SharedDAG n :=
    { gateCount := Fintype.card (PairLayout n D.gateCount)
      gates := fun k => pairNodes D enc (enc.symm k)
      rank := fun k => pairRank D (enc.symm k)
      rank_lt := fun k => pairRank_bound D (by omega) (enc.symm k)
      topological := fun k => by
        have h := pairTopological D enc (enc.symm k)
        cases hk : pairNodes D enc (enc.symm k) <;> simpa [hk] using h
      values := fun k => pairValues D (enc.symm k)
      semantics := fun k => by
        have h := pairSemantics D enc (enc.symm k)
        cases hk : pairNodes D enc (enc.symm k) <;> simpa [hk] using h
      outputs := fun i => enc (oldTag (D.outputs i)) }
  refine ⟨E, fun i j => enc (kTag i j 3), ?_, ?_⟩
  · change Fintype.card (PairLayout n D.gateCount) ≤ _
    rw [pairLayout_card]
    calc
      _ ≤ D.gateCount + n * D.gateCount + 3 * (n * D.gateCount) + 4 * n + 4 * (n * n) := by omega
      _ = _ := by ring
  · intro i j
    change pairValues D (enc.symm (enc (kTag i j 3))) = _
    rw [Equiv.symm_apply_apply]
    exact pairOutput_eq D i j

end FrobeniusSuppliedSyzygy

-- Source module: SyzygyIdentity
noncomputable section
open scoped BigOperators
namespace FrobeniusSuppliedSyzygy

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem prefixFrobenius_full {n : ℕ} (p : Poly n) :
    prefixFrobenius n p = p ^ 2 := by
  refine MvPolynomial.induction_on (motive := fun q => prefixFrobenius n q = q ^ 2) p ?_ ?_ ?_
  · intro c
    rw [prefixFrobenius_C, ← map_pow]
    congr 1
    fin_cases c
    · change (0 : ZMod 2) = 0 ^ 2
      simp
    · change (1 : ZMod 2) = 1 ^ 2
      simp
  · intro p q hp hq
    rw [map_add, hp, hq, add_pow_char _ _ 2]
  · intro p j hp
    rw [map_mul, hp, prefixFrobenius_X, if_pos j.isLt, mul_pow]

private theorem prefix_generator {n : ℕ} (cut : ℕ) (j : Fin n) :
    prefixFrobenius cut (booleanGenerator j) =
      if j.val < cut then booleanGenerator j ^ 2 else booleanGenerator j := by
  by_cases h : j.val < cut
  · simp only [booleanGenerator, map_add, map_pow, prefixFrobenius_X, if_pos h]
    rw [add_pow_char _ _ 2]
  · simp [booleanGenerator, h]

private theorem delta_generator_ne {n : ℕ} (i j : Fin n) (he : i ≠ j) :
    delta i (booleanGenerator j) = 0 := by
  apply mul_left_cancel₀ (booleanGenerator_nonzero i)
  have h : j.val < i.val + 1 ↔ j.val < i.val := by
    have hv : i.val ≠ j.val := fun h => he (Fin.ext h)
    omega
  rw [mul_zero, generator_delta, prefix_generator, prefix_generator]
  simp [h, CharTwo.add_self_eq_zero]

private theorem delta_generator_self {n : ℕ} (i : Fin n) :
    delta i (booleanGenerator i) = booleanGenerator i + 1 := by
  apply mul_left_cancel₀ (booleanGenerator_nonzero i)
  rw [generator_delta, prefix_generator, prefix_generator, if_pos (by omega),
    if_neg (Nat.lt_irrefl _)]
  ring

private theorem delta_sum {n : ℕ} {α : Type*} (i : Fin n) (s : Finset α) (f : α → Poly n) :
    delta i (∑ j ∈ s, f j) = ∑ j ∈ s, delta i (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [delta]
  | @insert a s ha ih => rw [Finset.sum_insert ha, delta_add, ih, Finset.sum_insert ha]

/-- The row telescopes with coefficient 1 before the pivot and Bᵢ after it. -/
private def rowPotential {n : ℕ} (i : Fin n) (cut : ℕ) (p : Poly n) : Poly n :=
  if cut ≤ i.val then prefixFrobenius cut p
  else booleanGenerator i * (prefixFrobenius cut p + p ^ 2)

private theorem sum_potential {n : ℕ} (f : ℕ → Poly n) (m : ℕ) :
    (∑ k ∈ Finset.range m, (f (k + 1) + f k)) = f m + f 0 := by
  induction m with
  | zero => simp [CharTwo.add_self_eq_zero]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    calc
      _ = f (m + 1) + f 0 + (f m + f m) := by ring
      _ = _ := by rw [CharTwo.add_self_eq_zero, add_zero]

private theorem row_term {n : ℕ} (D : SharedDAG n) (i j : Fin n) :
    booleanGenerator j * pairwiseEntry D i j =
      evalOutput D i * (booleanGenerator j * evalOutput D j) +
      delta i (booleanGenerator j * evalOutput D j) +
      (rowPotential i (j.val + 1) (evalOutput D i) + rowPotential i j.val (evalOutput D i)) := by
  have hstep := generator_delta j (evalOutput D i)
  rw [delta_mul i (booleanGenerator j), prefix_generator]
  rcases lt_trichotomy j.val i.val with h | h | h
  · have hne : i ≠ j := by intro e; subst j; exact (Nat.lt_irrefl _) h
    have hn : ¬i.val < j.val := by omega
    have hnext : j.val + 1 ≤ i.val := by omega
    simp only [pairwiseEntry, if_neg hne, if_neg hn, if_pos h,
      delta_generator_ne i j hne, mul_zero, zero_add, rowPotential,
      if_pos hnext, if_pos (Nat.le_of_lt h), ← hstep]
    ring
  · have he : j = i := Fin.ext h
    subst j
    have hnext : ¬i.val + 1 ≤ i.val := by omega
    have hz : pairwiseEntry D i i = 0 := by simp [pairwiseEntry]
    rw [hz, mul_zero]
    symm
    simp only [delta_generator_self, if_neg (Nat.lt_irrefl _), rowPotential, if_neg hnext,
      if_pos le_rfl]
    rw [hstep]
    calc
      _ = (booleanGenerator i * (evalOutput D i) ^ 2 + booleanGenerator i * (evalOutput D i) ^ 2) +
          (prefixFrobenius (i.val + 1) (evalOutput D i) + prefixFrobenius (i.val + 1) (evalOutput D i)) +
          (prefixFrobenius i.val (evalOutput D i) + prefixFrobenius i.val (evalOutput D i)) +
          (booleanGenerator i * prefixFrobenius (i.val + 1) (evalOutput D i) +
            booleanGenerator i * prefixFrobenius (i.val + 1) (evalOutput D i)) := by ring
      _ = 0 := by simp [CharTwo.add_self_eq_zero]
  · have hne : i ≠ j := by intro e; subst j; exact (Nat.lt_irrefl _) h
    have hn : ¬j.val < i.val := by omega
    have hnext : ¬j.val + 1 ≤ i.val := by omega
    have hnow : ¬j.val ≤ i.val := by omega
    simp only [pairwiseEntry, if_neg hne, if_pos h, if_neg hn,
      delta_generator_ne i j hne, mul_zero, zero_add, rowPotential,
      if_neg hnext, if_neg hnow]
    rw [← mul_add, add_add_add_comm, CharTwo.add_self_eq_zero, add_zero, ← hstep]
    ring

private theorem pairwise_symmetry {n : ℕ} (D : SharedDAG n) (i j : Fin n) :
    pairwiseEntry D i j = pairwiseEntry D j i := by
  by_cases he : i = j
  · subst j; rfl
  · have hv : i.val ≠ j.val := fun h => he (Fin.ext h)
    rcases lt_or_gt_of_ne hv with h | h
    · have hn : ¬j.val < i.val := by omega
      simp [pairwiseEntry, he, Ne.symm he, h, hn, mul_comm (evalOutput D i) (evalOutput D j)]
    · have hn : ¬i.val < j.val := by omega
      simp [pairwiseEntry, he, Ne.symm he, h, hn, mul_comm (evalOutput D i) (evalOutput D j)]

theorem pairwiseEntry_symmetric {n : ℕ} (D : SharedDAG n) (i j : Fin n) :
    pairwiseEntry D i j = pairwiseEntry D j i := pairwise_symmetry D i j

theorem pairwiseEntry_diagonal {n : ℕ} (D : SharedDAG n) (i : Fin n) :
    pairwiseEntry D i i = 0 := by simp [pairwiseEntry]

theorem pairwiseEntry_decomposes {n : ℕ} (D : SharedDAG n)
    (hs : ∑ j : Fin n, booleanGenerator j * evalOutput D j = 0) (i : Fin n) :
    evalOutput D i = ∑ j : Fin n, booleanGenerator j * pairwiseEntry D i j := by
  symm
  simp_rw [row_term D i]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← delta_sum, hs]
  simp only [mul_zero, show delta i (0 : Poly n) = 0 by simp [delta], zero_add]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => rowPotential i (k + 1) (evalOutput D i) +
    rowPotential i k (evalOutput D i)), sum_potential (fun k => rowPotential i k (evalOutput D i))]
  have hi : ¬n ≤ i.val := by omega
  simp [rowPotential, hi, prefixFrobenius_full, CharTwo.add_self_eq_zero]

end FrobeniusSuppliedSyzygy

theorem solution : FrobeniusSuppliedSyzygy.SyzygyExtractionStatement := by
  refine ⟨4, by decide, ?_⟩
  intro n T D hDegree hSyzygy
  obtain ⟨E, kout, hCost, hValues⟩ := FrobeniusSuppliedSyzygy.pairwise_dag_exists D
  exact ⟨E, kout, hCost, hValues, FrobeniusSuppliedSyzygy.pairwiseEntry_symmetric D,
    FrobeniusSuppliedSyzygy.pairwiseEntry_diagonal D, FrobeniusSuppliedSyzygy.pairwiseEntry_decomposes D hSyzygy,
    FrobeniusSuppliedSyzygy.pairwiseEntry_degree D hDegree⟩

#print axioms solution
