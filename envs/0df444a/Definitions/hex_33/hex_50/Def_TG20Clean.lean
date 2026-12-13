-- Prove2me | Definitions.hex_33.hex_50.Def_TG20Clean
-- name    : TG20Clean
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T00:59:43.825508+00:00
-- url     : https://prove2.me/theorems/3350b605-d101-5313-b970-ecd3fd43329f
-- title:
--   Type I port chunk TG20Clean
-- statement:
--   Ported chunk of the calr3/ternary-goldbach formalization: TG20Clean
-- source:
--   https://github.com/calr3/ternary-goldbach

import Definitions.hex_cc.hex_ed.Def_TG19Clean
import Definitions.hex_c9.hex_5c.Def_TG12_TypeIProof
import Mathlib
open MeasureTheory
open scoped BigOperators Classical

-- ==== MinorArcs/T2Kernel.lean ====

/-!
# Kernel tools for the `T₂` computations

Data structures and functions evaluated by the kernel (`decide +kernel`) in `SmallG2.lean` and
`G2TailNum.lean`, with their specifications:
* `Tr`: a binary trie on `ℕ` keys (`Tr.get_set`);
* `oddPrimes a`: the odd prime factors of `a` by trial division (`mem_oddPrimes`);
* `dvs ps`: the divisors of a product of distinct primes, with their Möbius signs (`sum_dvs`);
* `lloN/lloD ≤ log(1 + 1/k) ≤ lhiN/lhiD` (six terms of the artanh series).
-/

open Finset

namespace TernaryGoldbach.MinorArcs.T2K

/-! ### A binary trie -/

/-- A binary trie: key `0` at the root, odd keys `k` in the left subtree at `k / 2`, even keys
`k ≠ 0` in the right subtree at `k / 2`. -/
inductive Tr (α : Type) where
  | nil
  | node (v : α) (l r : Tr α)

variable {α : Type}

/-- The value at key `k` (default `z`). -/
def Tr.get (z : α) : Tr α → ℕ → α
  | .nil, _ => z
  | .node v l r, k => if k = 0 then v else if k % 2 = 1 then l.get z (k / 2) else r.get z (k / 2)

/-- Root value and subtrees. -/
def Tr.view (z : α) : Tr α → α × Tr α × Tr α
  | .nil => (z, .nil, .nil)
  | .node v l r => (v, l, r)

/-- Set key `k` to `x` (fuel `f`; enough if `2k + 1 < 2^f`). -/
def Tr.set (z : α) : ℕ → Tr α → ℕ → α → Tr α
  | 0, t, _, _ => t
  | f + 1, t, k, x =>
    let w := t.view z
    if k = 0 then .node x w.2.1 w.2.2
    else if k % 2 = 1 then .node w.1 (Tr.set z f w.2.1 (k / 2) x) w.2.2
    else .node w.1 w.2.1 (Tr.set z f w.2.2 (k / 2) x)

theorem Tr.get_view (z : α) (t : Tr α) (k : ℕ) :
    t.get z k = if k = 0 then (t.view z).1 else if k % 2 = 1 then (t.view z).2.1.get z (k / 2)
      else (t.view z).2.2.get z (k / 2) := by
  cases t <;> simp [Tr.get, Tr.view]

theorem Tr.get_node (z v : α) (l r : Tr α) (k : ℕ) :
    (Tr.node v l r).get z k = if k = 0 then v else if k % 2 = 1 then l.get z (k / 2)
      else r.get z (k / 2) := rfl

theorem Tr.get_set (z : α) : ∀ (f : ℕ) (t : Tr α) (k j : ℕ) (x : α), 2 * k + 1 < 2 ^ f →
    (Tr.set z f t k x).get z j = if j = k then x else t.get z j := by
  intro f
  induction f with
  | zero => intro t k j x h; simp at h
  | succ f ih =>
    intro t k j x hk
    rw [Tr.get_view z t j]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [Tr.set, ite_true, Tr.get_node]
      by_cases hj : j = 0 <;> simp [hj]
    · have hk' : 2 * (k / 2) + 1 < 2 ^ f := by
        have h1 : k < 2 ^ f := by rw [pow_succ] at hk; omega
        have h2 : 2 * (k / 2) ≤ k := Nat.mul_div_le k 2
        have h3 : 2 ^ f % 2 = 0 ∨ f = 0 := by
          rcases f with _ | f
          · right; rfl
          · left; rw [pow_succ]; simp
        rcases h3 with h3 | h3
        · omega
        · subst h3; simp at h1; omega
      by_cases hko : k % 2 = 1
      · simp only [Tr.set, hk0, ite_false, hko, ite_true, Tr.get_node]
        by_cases hj : j = 0
        · simp [hj, Ne.symm hk0]
        · simp only [hj, ite_false]
          by_cases hjo : j % 2 = 1
          · simp only [hjo, ite_true]
            rw [ih _ _ _ _ hk']
            have : j / 2 = k / 2 ↔ j = k := by omega
            simp [this]
          · have : j ≠ k := by omega
            simp [hjo, this]
      · simp only [Tr.set, hk0, ite_false, hko, Tr.get_node]
        by_cases hj : j = 0
        · simp [hj, Ne.symm hk0]
        · simp only [hj, ite_false]
          by_cases hjo : j % 2 = 1
          · have : j ≠ k := by omega
            simp [hjo, this]
          · simp only [hjo, ite_false]
            rw [ih _ _ _ _ hk']
            have : j / 2 = k / 2 ↔ j = k := by omega
            simp [this]

theorem Tr.get_nil (z : α) (k : ℕ) : (Tr.nil : Tr α).get z k = z := rfl

/-! ### Trial division -/

/-- Divide out all factors `p` (fuel `f`). -/
def strip : ℕ → ℕ → ℕ → ℕ
  | 0, m, _ => m
  | f + 1, m, p => if m % p = 0 then strip f (m / p) p else m

theorem strip_spec {p : ℕ} (hp : p.Prime) : ∀ (f m : ℕ), 0 < m → m < 2 ^ f →
    0 < strip f m p ∧ strip f m p ∣ m ∧ ∀ q, q.Prime → (q ∣ strip f m p ↔ q ∣ m ∧ q ≠ p) := by
  intro f
  induction f with
  | zero => intro m h0 h1; simp at h1; omega
  | succ f ih =>
    intro m h0 h1
    simp only [strip]
    split_ifs with hd
    · have hpd : p ∣ m := Nat.dvd_of_mod_eq_zero hd
      have h2 := hp.two_le
      have hm0 : 0 < m / p := Nat.div_pos (Nat.le_of_dvd h0 hpd) hp.pos
      have hm1 : m / p < 2 ^ f := by
        rw [Nat.div_lt_iff_lt_mul hp.pos]; rw [pow_succ] at h1; nlinarith
      obtain ⟨a1, a2, a3⟩ := ih (m / p) hm0 hm1
      refine ⟨a1, a2.trans (Nat.div_dvd_of_dvd hpd), fun q hq => ?_⟩
      rw [a3 q hq]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1.trans (Nat.div_dvd_of_dvd hpd), h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        have hc : Nat.Coprime q p := (Nat.coprime_primes hq hp).2 h2
        obtain ⟨k, hk⟩ := hpd
        rw [hk, Nat.mul_div_cancel_left _ hp.pos]
        rw [hk] at h1
        exact hc.dvd_of_dvd_mul_left h1
    · refine ⟨h0, dvd_rfl, fun q hq => ⟨fun h => ⟨h, fun e => hd ?_⟩, fun h => h.1⟩⟩
      subst e; exact Nat.mod_eq_zero_of_dvd h

theorem strip_spec' {p : ℕ} (hp : p.Prime) {m : ℕ} (h0 : 0 < m) :
    0 < strip m m p ∧ strip m m p ∣ m ∧ ∀ q, q.Prime → (q ∣ strip m m p ↔ q ∣ m ∧ q ≠ p) :=
  strip_spec hp m m h0 Nat.lt_two_pow_self

/-- The primes `≥ d` dividing `m`, by trial division with odd `d` (fuel `f`). -/
def opr : ℕ → ℕ → ℕ → List ℕ
  | 0, m, _ => if m ≤ 1 then [] else [m]
  | f + 1, m, d => if m ≤ 1 then [] else if m < d * d then [m]
      else if m % d = 0 then d :: opr f (strip m m d) (d + 2) else opr f m (d + 2)

/-- The odd prime factors of `a`. -/
def oddPrimes (a : ℕ) : List ℕ := opr a (strip a a 2) 3

theorem prime_of_small {m d : ℕ} (h1 : 1 < m) (hd : ∀ q, q.Prime → q ∣ m → d ≤ q) (hm : m < d * d) :
    m.Prime := by
  by_contra hnp
  have hmf := Nat.minFac_prime (show m ≠ 1 by omega)
  have h1' := hd _ hmf (Nat.minFac_dvd m)
  have := Nat.minFac_sq_le_self (by omega) hnp
  nlinarith

theorem opr_spec : ∀ (f m d : ℕ), 3 ≤ d → d % 2 = 1 → 0 < m → m % 2 = 1 →
    (∀ q, q.Prime → q ∣ m → d ≤ q) → m < (d + 2 * f) * (d + 2 * f) →
    (∀ q, q ∈ opr f m d ↔ q.Prime ∧ q ∣ m) ∧ (opr f m d).Nodup ∧ ∀ q ∈ opr f m d, d ≤ q := by
  have single : ∀ m d : ℕ, 0 < m → (∀ q, q.Prime → q ∣ m → d ≤ q) → m < d * d →
      (∀ q, q ∈ (if m ≤ 1 then [] else [m]) ↔ q.Prime ∧ q ∣ m) ∧
        (if m ≤ 1 then [] else [m]).Nodup ∧ ∀ q ∈ (if m ≤ 1 then [] else [m]), d ≤ q := by
    intro m d h0 hd hm
    split_ifs with h1
    · have : m = 1 := by omega
      subst this
      refine ⟨fun q => ?_, List.nodup_nil, fun q h => by simp at h⟩
      simp only [List.not_mem_nil, false_iff, not_and]
      exact fun hq hq1 => hq.one_lt.ne' (Nat.dvd_one.1 hq1)
    · have hp := prime_of_small (by omega) hd hm
      refine ⟨fun q => ?_, List.nodup_singleton _, fun q hq => ?_⟩
      · simp only [List.mem_singleton]
        constructor
        · rintro rfl; exact ⟨hp, dvd_rfl⟩
        · rintro ⟨hq, hqm⟩; exact ((Nat.prime_dvd_prime_iff_eq hq hp).1 hqm)
      · rw [List.mem_singleton.1 hq]; exact hd m hp dvd_rfl
  intro f
  induction f with
  | zero =>
    intro m d _ _ h0 _ hd hm
    simp only [opr]
    exact single m d h0 hd (by simpa using hm)
  | succ f ih =>
    intro m d h3 hdo h0 hmo hd hm
    simp only [opr]
    by_cases h1 : m ≤ 1
    · simp only [h1, ↓reduceIte]
      have := single m d h0 hd
      simp only [h1, ite_true] at this
      exact this (by nlinarith)
    simp only [h1, ↓reduceIte]
    by_cases hsm : m < d * d
    · simp only [hsm, ↓reduceIte]
      have := single m d h0 hd hsm
      simp only [h1, ite_false] at this
      exact this
    simp only [hsm, ↓reduceIte]
    have hodd : ∀ q, q.Prime → q ∣ m → q % 2 = 1 := by
      intro q hq hqm
      rcases hq.eq_two_or_odd with h | h
      · subst h; omega
      · exact h
    by_cases hdm : m % d = 0
    · simp only [hdm, ↓reduceIte]
      have hdd : d ∣ m := Nat.dvd_of_mod_eq_zero hdm
      have hdp : d.Prime := by
        have hmf := Nat.minFac_prime (show d ≠ 1 by omega)
        have := hd _ hmf ((Nat.minFac_dvd d).trans hdd)
        have hle := Nat.minFac_le (show 0 < d by omega)
        rw [← le_antisymm hle this]; exact hmf
      obtain ⟨s0, s1, s2⟩ := strip_spec' hdp h0
      set m' := strip m m d
      have hm'o : m' % 2 = 1 := by
        rcases Nat.even_or_odd m' with he | ho
        · exfalso; have := (even_iff_two_dvd.1 he).trans s1; omega
        · exact Nat.odd_iff.1 ho
      have hd' : ∀ q, q.Prime → q ∣ m' → d + 2 ≤ q := by
        intro q hq hqm
        obtain ⟨hqm', hqd⟩ := (s2 q hq).1 hqm
        have := hd q hq hqm'
        have := hodd q hq hqm'
        omega
      have hm' : m' < (d + 2 + 2 * f) * (d + 2 + 2 * f) := by
        have := Nat.le_of_dvd h0 s1
        nlinarith
      obtain ⟨i1, i2, i3⟩ := ih m' (d + 2) (by omega) (by omega) s0 hm'o hd' hm'
      refine ⟨fun q => ?_, ?_, ?_⟩
      · rw [List.mem_cons, i1]
        constructor
        · rintro (rfl | ⟨hq, hqm⟩)
          · exact ⟨hdp, hdd⟩
          · exact ⟨hq, hqm.trans s1⟩
        · rintro ⟨hq, hqm⟩
          by_cases hqd : q = d
          · left; exact hqd
          · right; exact ⟨hq, (s2 q hq).2 ⟨hqm, hqd⟩⟩
      · refine List.nodup_cons.2 ⟨fun h => ?_, i2⟩
        have := i3 d h; omega
      · intro q hq
        rcases List.mem_cons.1 hq with rfl | hq
        · exact le_rfl
        · have := i3 q hq; omega
    · simp only [hdm, ↓reduceIte]
      have hd' : ∀ q, q.Prime → q ∣ m → d + 2 ≤ q := by
        intro q hq hqm
        have h1 := hd q hq hqm
        have h2 := hodd q hq hqm
        have h3 : q ≠ d := by rintro rfl; exact hdm (Nat.mod_eq_zero_of_dvd hqm)
        omega
      obtain ⟨i1, i2, i3⟩ := ih m (d + 2) (by omega) (by omega) h0 hmo hd' (by nlinarith)
      exact ⟨i1, i2, fun q hq => by have := i3 q hq; omega⟩

theorem oddPrimes_spec {a : ℕ} (ha : 0 < a) :
    (∀ q, q ∈ oddPrimes a ↔ q.Prime ∧ q ∣ a ∧ q ≠ 2) ∧ (oddPrimes a).Nodup := by
  obtain ⟨s0, s1, s2⟩ := strip_spec' Nat.prime_two ha
  set m := strip a a 2
  have hmo : m % 2 = 1 := by
    rcases Nat.even_or_odd m with he | ho
    · exfalso; have := (s2 2 Nat.prime_two).1 (even_iff_two_dvd.1 he); exact this.2 rfl
    · exact Nat.odd_iff.1 ho
  have hd : ∀ q, q.Prime → q ∣ m → 3 ≤ q := by
    intro q hq hqm
    have := ((s2 q hq).1 hqm).2
    have := hq.two_le
    omega
  have hm : m < (3 + 2 * a) * (3 + 2 * a) := by
    have := Nat.le_of_dvd ha s1; nlinarith
  obtain ⟨i1, i2, -⟩ := opr_spec a m 3 le_rfl rfl s0 hmo hd hm
  refine ⟨fun q => ?_, i2⟩
  unfold oddPrimes
  rw [i1]
  constructor
  · rintro ⟨hq, hqm⟩; exact ⟨hq, ((s2 q hq).1 hqm).1, ((s2 q hq).1 hqm).2⟩
  · rintro ⟨hq, hqa, hq2⟩; exact ⟨hq, (s2 q hq).2 ⟨hqa, hq2⟩⟩

theorem mem_oddPrimes {a q : ℕ} (ha : 0 < a) : q ∈ oddPrimes a ↔ q.Prime ∧ q ∣ a ∧ q ≠ 2 :=
  (oddPrimes_spec ha).1 q

theorem nodup_oddPrimes {a : ℕ} (ha : 0 < a) : (oddPrimes a).Nodup := (oddPrimes_spec ha).2

theorem toFinset_oddPrimes {a : ℕ} (ha : 0 < a) :
    (oddPrimes a).toFinset = a.primeFactors.filter (· ≠ 2) := by
  ext q
  rw [List.mem_toFinset, mem_oddPrimes ha, mem_filter, Nat.mem_primeFactors]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2, by omega⟩, h3⟩
  · rintro ⟨⟨h1, h2, -⟩, h3⟩; exact ⟨h1, h2, h3⟩

/-- For odd `n`, `∏ (oddPrimes n) = ∏_{p ∣ n} p`. -/
theorem prod_oddPrimes {n : ℕ} (hn : Odd n) : (oddPrimes n).prod = ∏ p ∈ n.primeFactors, p := by
  have hn0 : 0 < n := hn.pos
  have h := List.prod_toFinset (fun p : ℕ => p) (nodup_oddPrimes hn0)
  rw [List.map_id'] at h
  rw [← h, toFinset_oddPrimes hn0, filter_true_of_mem]
  intro p hp h2
  subst h2
  exact (Nat.not_even_iff_odd.2 hn) (even_iff_two_dvd.2 (Nat.dvd_of_mem_primeFactors hp))

theorem squarefree_iff_prod_oddPrimes {n : ℕ} (hn : Odd n) :
    Squarefree n ↔ (oddPrimes n).prod = n := by
  rw [prod_oddPrimes hn]
  constructor
  · exact Nat.prod_primeFactors_of_squarefree
  · intro h
    rw [← h]
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_)
      fun p hp => (Nat.prime_of_mem_primeFactors hp).prime.squarefree
    simp only [Function.onFun, ← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq)).2 hpq

/-! ### Divisors of a product of distinct primes -/

/-- The divisors of `∏ ps` with signs: `true` for `μ = 1`. -/
def dvs : List ℕ → List (ℕ × Bool)
  | [] => [(1, true)]
  | p :: ps => let r := dvs ps; r ++ r.map (fun x => (x.1 * p, !x.2))

open ArithmeticFunction in
theorem dvs_spec : ∀ ps : List ℕ, ps.Nodup → (∀ p ∈ ps, p.Prime) →
    ((dvs ps).map Prod.fst).Nodup ∧ (∀ d, d ∈ (dvs ps).map Prod.fst ↔ d ∣ ps.prod) ∧
      ∀ x ∈ dvs ps, (moebius x.1 : ℤ) = if x.2 then 1 else -1 := by
  intro ps
  induction ps with
  | nil =>
    intro _ _
    refine ⟨by simp [dvs], fun d => by simp [dvs], fun x hx => ?_⟩
    simp only [dvs, List.mem_singleton] at hx
    subst hx; simp
  | cons p ps ih =>
    intro hnd hpr
    obtain ⟨hp_nin, hnd'⟩ := List.nodup_cons.1 hnd
    have hp : p.Prime := hpr p List.mem_cons_self
    obtain ⟨i1, i2, i3⟩ := ih hnd' fun q hq => hpr q (List.mem_cons_of_mem _ hq)
    have hpP : ¬ p ∣ ps.prod := by
      intro h
      obtain ⟨q, hq, hpq⟩ := (Prime.dvd_prod_iff hp.prime).1 h
      have hq' : q.Prime := hpr q (List.mem_cons_of_mem _ hq)
      rw [(Nat.prime_dvd_prime_iff_eq hp hq')] at hpq
      subst hpq; exact hp_nin hq
    have hnotdvd : ∀ e, e ∣ ps.prod → ¬ p ∣ e := fun e he hpe => hpP (hpe.trans he)
    simp only [dvs, List.map_append, List.map_map]
    have hfun : (Prod.fst ∘ fun x : ℕ × Bool => (x.1 * p, !x.2)) = (fun e => e * p) ∘ Prod.fst := by
      funext x; rfl
    rw [hfun, ← List.map_map]
    refine ⟨?_, fun d => ?_, fun x hx => ?_⟩
    · refine List.nodup_append.2 ⟨i1, (i1.map (fun a b h => Nat.eq_of_mul_eq_mul_right hp.pos h)), ?_⟩
      intro a ha b hb hab
      subst hab
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hb
      exact hnotdvd _ ((i2 _).1 ha) (dvd_mul_left p e)
    · rw [List.mem_append, i2, List.mem_map, List.prod_cons]
      constructor
      · rintro (h | ⟨e, he, rfl⟩)
        · exact h.mul_left p
        · rw [mul_comm e p]; exact Nat.mul_dvd_mul_left p ((i2 e).1 he)
      · intro h
        by_cases hpd : p ∣ d
        · right
          obtain ⟨e, rfl⟩ := hpd
          refine ⟨e, (i2 e).2 ((Nat.mul_dvd_mul_iff_left hp.pos).1 h), mul_comm _ _⟩
        · left
          exact ((Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpd))).dvd_of_dvd_mul_left h
    · rcases List.mem_append.1 hx with hx | hx
      · exact i3 x hx
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        have hyd : y.1 ∣ ps.prod := (i2 y.1).1 (List.mem_map_of_mem hy)
        have hc : Nat.Coprime y.1 p :=
          Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 (hnotdvd _ hyd))
        simp only
        rw [isMultiplicative_moebius.map_mul_of_coprime hc, moebius_apply_prime hp]
        rw [i3 y hy]
        cases y.2 <;> simp

theorem toFinset_dvs {ps : List ℕ} (hnd : ps.Nodup) (hpr : ∀ p ∈ ps, p.Prime) :
    ((dvs ps).map Prod.fst).toFinset = ps.prod.divisors := by
  have h0 : ps.prod ≠ 0 := List.prod_ne_zero (fun h => (Nat.not_prime_zero (hpr 0 h)))
  ext d
  rw [List.mem_toFinset, (dvs_spec ps hnd hpr).2.1, Nat.mem_divisors]
  exact ⟨fun h => ⟨h, h0⟩, fun h => h.1⟩

/-- Sums over `dvs ps` are sums over the divisors of `∏ ps`. -/
theorem sum_dvs {β : Type*} [AddCommMonoid β] (g : ℕ → β) {ps : List ℕ} (hnd : ps.Nodup)
    (hpr : ∀ p ∈ ps, p.Prime) :
    ((dvs ps).map (fun x => g x.1)).sum = ∑ d ∈ ps.prod.divisors, g d := by
  rw [← toFinset_dvs hnd hpr, List.sum_toFinset _ (dvs_spec ps hnd hpr).1, List.map_map]
  rfl

theorem coprime_prod_of_not_mem {p : ℕ} {ps : List ℕ} (hp : p.Prime) (hpr : ∀ q ∈ ps, q.Prime)
    (hn : p ∉ ps) : Nat.Coprime p ps.prod := by
  rw [Nat.Prime.coprime_iff_not_dvd hp]
  intro h
  obtain ⟨q, hq, hpq⟩ := (Prime.dvd_prod_iff hp.prime).1 h
  rw [Nat.prime_dvd_prime_iff_eq hp (hpr q hq)] at hpq
  subst hpq; exact hn hq

open ArithmeticFunction in
theorem sigma_prod_primes : ∀ ps : List ℕ, ps.Nodup → (∀ p ∈ ps, p.Prime) →
    sigma 1 ps.prod = (ps.map (· + 1)).prod := by
  intro ps
  induction ps with
  | nil => intro _ _; simp
  | cons p ps ih =>
    intro hnd hpr
    obtain ⟨hn, hnd'⟩ := List.nodup_cons.1 hnd
    have hp := hpr p List.mem_cons_self
    have hpr' : ∀ q ∈ ps, q.Prime := fun q hq => hpr q (List.mem_cons_of_mem _ hq)
    rw [List.prod_cons, isMultiplicative_sigma.map_mul_of_coprime
      (coprime_prod_of_not_mem hp hpr' hn), ih hnd' hpr', List.map_cons, List.prod_cons]
    have := sigma_one_apply_prime_pow (i := 1) hp
    rw [pow_one] at this
    rw [this]
    simp [Finset.sum_range_succ, add_comm]

open ArithmeticFunction in
theorem moebius_prod_primes : ∀ ps : List ℕ, ps.Nodup → (∀ p ∈ ps, p.Prime) →
    moebius ps.prod = (-1) ^ ps.length := by
  intro ps
  induction ps with
  | nil => intro _ _; simp
  | cons p ps ih =>
    intro hnd hpr
    obtain ⟨hn, hnd'⟩ := List.nodup_cons.1 hnd
    have hp := hpr p List.mem_cons_self
    have hpr' : ∀ q ∈ ps, q.Prime := fun q hq => hpr q (List.mem_cons_of_mem _ hq)
    rw [List.prod_cons, isMultiplicative_moebius.map_mul_of_coprime
      (coprime_prod_of_not_mem hp hpr' hn), ih hnd' hpr', moebius_apply_prime hp, List.length_cons,
      pow_succ]
    ring

/-! ### `log(1 + 1/k)`: six terms of `2 artanh(1/(2k+1))` -/

def lnum (q : ℕ) : ℕ := 2 * (3465 * q ^ 10 + 1155 * q ^ 8 + 693 * q ^ 6 + 495 * q ^ 4 + 385 * q ^ 2 + 315)
def lloN (k : ℕ) : ℕ := lnum (2 * k + 1)
def lloD (k : ℕ) : ℕ := 3465 * (2 * k + 1) ^ 11
def lhiN (k : ℕ) : ℕ := 13 * (4 * k * (k + 1)) * lnum (2 * k + 1) + 6930
def lhiD (k : ℕ) : ℕ := 45045 * (2 * k + 1) ^ 11 * (4 * k * (k + 1))

theorem log_bounds {k : ℕ} (hk : 1 ≤ k) :
    (lloN k : ℝ) / lloD k ≤ Real.log (1 + 1 / k) ∧ Real.log (1 + 1 / k) ≤ (lhiN k : ℝ) / lhiD k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨h1, h2⟩ := TernaryGoldbach.Prelim.RamPf.log_one_add_inv_bounds hk0 6
  rw [one_div]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h1 h2
  have hq : (0 : ℝ) < 2 * k + 1 := by positivity
  have hkk : (0 : ℝ) < 4 * k * (k + 1) := by positivity
  constructor
  · refine le_trans (le_of_eq ?_) h1
    simp only [lloN, lloD, lnum]
    push_cast
    field_simp
    ring
  · refine h2.trans (le_of_eq ?_)
    simp only [lhiN, lhiD, lnum]
    push_cast
    have : (1 : ℝ) - (1 / (2 * k + 1)) ^ 2 = 4 * k * (k + 1) / (2 * k + 1) ^ 2 := by
      field_simp; ring
    rw [this]
    field_simp
    ring

end TernaryGoldbach.MinorArcs.T2K
-- ==== MinorArcs/Montgomery.lean ====

/-!
# Ramanujan sums and Montgomery's inequality

* `ramanujan_coprime`: `∑_{a mod q, (a,q)=1} e(an/q) = μ(q)` for `(n, q) = 1`.
* `montgomery_ineq`: for squarefree `r` and `a(n)` supported on `n` coprime to `r`,
  `|S(α)|² ≤ φ(r) ∑_{b mod r, (b,r)=1} |S(α + b/r)|²`, where `S(β) = ∑ a(n) e(βn)`.
  This is Montgomery's inequality [Mon68], [IK04, Lemma 7.15] in the case `ω(p) = 1` used by
  [H, (5.40), (5.46)]; in this case it is just Cauchy–Schwarz plus the Ramanujan sum.
-/

open Finset Complex
open ArithmeticFunction (moebius)
open scoped ArithmeticFunction.Moebius

namespace TernaryGoldbach

theorem e_eq_one_iff (t : ℝ) : e t = 1 ↔ ∃ n : ℤ, t = n := by
  rw [e, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, I_ne_zero]
    have : ((t : ℂ) - n) * (2 * Real.pi * I) = 0 := by rw [sub_mul, ← hn]; ring
    have := (mul_eq_zero.1 this).resolve_right hpi
    exact_mod_cast sub_eq_zero.1 this
  · rintro ⟨n, rfl⟩; exact ⟨n, by push_cast; ring⟩

theorem e_nat_mul' (b : ℕ) (t : ℝ) : e (b * t) = e t ^ b := by
  rw [e, e, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

/-- `∑_{b < m} e(bn/m) = m` if `m ∣ n`, `0` otherwise. -/
theorem sum_e_range (m n : ℕ) (hm : 1 ≤ m) :
    ∑ b ∈ range m, e (b * n / m) = if m ∣ n then (m : ℂ) else 0 := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hterm : ∀ b : ℕ, e (b * n / m) = e (n / m) ^ b := fun b => by
    rw [← e_nat_mul']; congr 1; ring
  simp_rw [hterm]
  split_ifs with hdvd
  · obtain ⟨k, rfl⟩ := hdvd
    have : e ((m : ℝ) * k / m) = 1 := (e_eq_one_iff _).2 ⟨k, by push_cast; field_simp⟩
    push_cast
    simp [this]
  · have hne : e (n / m) ≠ 1 := by
      intro h
      obtain ⟨k, hk⟩ := (e_eq_one_iff _).1 h
      apply hdvd
      have : (n : ℝ) = m * k := by field_simp at hk; linarith
      have hk0 : (0 : ℤ) ≤ k := by
        by_contra hneg; push Not at hneg
        have : (k : ℝ) < 0 := by exact_mod_cast hneg
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith [show (0 : ℝ) < m by positivity]
      have hz : (n : ℤ) = m * k := by exact_mod_cast this
      refine ⟨k.toNat, ?_⟩
      have : ((n : ℕ) : ℤ) = ((m * k.toNat : ℕ) : ℤ) := by
        push_cast; rw [Int.toNat_of_nonneg hk0]; exact hz
      exact_mod_cast this
    rw [geom_sum_eq hne]
    have : e (n / m) ^ m = 1 := by
      rw [← e_nat_mul', (e_eq_one_iff _).2 ⟨n, by push_cast; field_simp⟩]
    rw [this]; simp

theorem sum_moebius_divisors (g : ℕ) (_hg : 1 ≤ g) :
    ∑ d ∈ g.divisors, (μ d : ℂ) = if g = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℂ => f g)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℂ))
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  rw [← h]
  simp [ArithmeticFunction.intCoe_apply]

/-- **Ramanujan sum at `n` coprime to `q`**: `∑_{a < q, (a,q)=1} e(an/q) = μ(q)`. -/
theorem ramanujan_coprime (q n : ℕ) (hq : 1 ≤ q) (hn : Nat.Coprime n q) :
    ∑ a ∈ (range q).filter q.Coprime, e (a * n / q) = μ q := by
  rw [sum_filter]
  -- Möbius inversion of the coprimality condition.
  have h1 : ∀ a ∈ range q, (if q.Coprime a then e (a * n / q) else 0) =
      ∑ d ∈ q.divisors, if d ∣ a then (μ d : ℂ) * e (a * n / q) else 0 := by
    intro a _
    have hg : 1 ≤ Nat.gcd q a := Nat.gcd_pos_of_pos_left _ (by omega)
    have := sum_moebius_divisors (Nat.gcd q a) hg
    rw [← sum_filter]
    have hfilt : q.divisors.filter (· ∣ a) = (Nat.gcd q a).divisors := by
      ext d
      simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨⟨h1, h2⟩, by omega⟩
      · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨⟨h1, by omega⟩, h2⟩
    rw [hfilt, ← sum_mul, this]
    simp only [Nat.Coprime]
    split_ifs <;> simp
  rw [sum_congr rfl h1, sum_comm]
  -- The inner sums.
  have h2 : ∀ d ∈ q.divisors, (∑ a ∈ range q, if d ∣ a then (μ d : ℂ) * e (a * n / q) else 0) =
      if d = q then (μ q : ℂ) else 0 := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    obtain ⟨⟨m, hm⟩, _⟩ := hd
    have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hm; omega)
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (by rintro rfl; simp at hm; omega)
    rw [← sum_filter, ← mul_sum]
    have himg : (range q).filter (d ∣ ·) = (range m).map ⟨(d * ·), mul_right_injective₀ hd0.ne'⟩ := by
      ext a
      simp only [mem_filter, mem_range, mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨ha, ⟨b, rfl⟩⟩
        exact ⟨b, by rw [hm] at ha; exact (Nat.mul_lt_mul_left hd0).1 ha, rfl⟩
      · rintro ⟨b, hb, rfl⟩
        exact ⟨by rw [hm]; exact (Nat.mul_lt_mul_left hd0).2 hb, dvd_mul_right _ _⟩
    rw [himg, sum_map]
    have h3 : ∀ b ∈ range m, e (((d * b : ℕ) : ℝ) * n / q) = e (b * n / m) := by
      intro b _
      congr 1; rw [hm]; push_cast
      have : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
      field_simp
    simp only [Function.Embedding.coeFn_mk]
    rw [sum_congr rfl h3, sum_e_range m n hm1]
    by_cases hmn : m ∣ n
    · have hm1' : m = 1 := by
        have : m ∣ Nat.gcd n q := Nat.dvd_gcd hmn ⟨d, by rw [hm]; ring⟩
        rw [hn] at this; exact Nat.dvd_one.1 this
      have hdq : d = q := by rw [hm, hm1', mul_one]
      rw [if_pos hmn, if_pos hdq, hm1', hdq]; simp
    · rw [if_neg hmn, mul_zero, if_neg]
      rintro rfl
      apply hmn
      have : m = 1 := by
        have : d * m = d * 1 := by rw [← hm, mul_one]
        exact Nat.eq_of_mul_eq_mul_left hd0 this
      rw [this]; exact one_dvd _
  rw [sum_congr rfl h2, sum_ite_eq']
  simp [Nat.mem_divisors, show q ≠ 0 by omega]

/-- **Montgomery's inequality** (case `ω(p) = 1`): for squarefree `r` and `a(n)` supported on
`n` coprime to `r`, `|S(α)|² ≤ φ(r) ∑_{b < r, (b,r)=1} |S(α + b/r)|²`. -/
theorem montgomery_ineq {r : ℕ} (hr : Squarefree r) (s : Finset ℕ) (a : ℕ → ℂ)
    (hs : ∀ n ∈ s, Nat.Coprime n r) (α : ℝ) :
    ‖∑ n ∈ s, a n * e (α * n)‖ ^ 2 ≤
      (Nat.totient r : ℝ) * ∑ b ∈ (range r).filter r.Coprime,
        ‖∑ n ∈ s, a n * e ((α + b / r) * n)‖ ^ 2 := by
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero (by rintro rfl; exact not_squarefree_zero hr)
  set T := (range r).filter r.Coprime
  have hsum : ∑ b ∈ T, ∑ n ∈ s, a n * e ((α + b / r) * n) =
      (μ r : ℂ) * ∑ n ∈ s, a n * e (α * n) := by
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun n hn => ?_
    have : ∀ b ∈ T, a n * e ((α + b / r) * n) = a n * e (α * n) * e (b * n / r) := by
      intro b _; rw [mul_assoc, ← e_add]; congr 2; ring
    rw [sum_congr rfl this, ← mul_sum, ramanujan_coprime r n hr1 (hs n hn)]
    ring
  have hμ : ‖(μ r : ℂ)‖ = 1 := by
    rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hr
  have h1 : ‖∑ n ∈ s, a n * e (α * n)‖ ≤ ∑ b ∈ T, ‖∑ n ∈ s, a n * e ((α + b / r) * n)‖ := by
    have := norm_sum_le T (fun b => ∑ n ∈ s, a n * e ((α + b / r) * n))
    rw [hsum, norm_mul, hμ, one_mul] at this; exact this
  have h2 := sq_sum_le_card_mul_sum_sq (s := T) (f := fun b => ‖∑ n ∈ s, a n * e ((α + b / r) * n)‖)
  have hcard : (#T : ℝ) = Nat.totient r := by rw [Nat.totient_eq_card_coprime]
  rw [hcard] at h2
  calc ‖∑ n ∈ s, a n * e (α * n)‖ ^ 2 ≤ (∑ b ∈ T, ‖∑ n ∈ s, a n * e ((α + b / r) * n)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

end TernaryGoldbach
-- ==== MinorArcs/TypeI2Total.lean ====

/-!
# Type I totals [H, §6.2.2]: `S_{I,2}` for `q ≤ Q/V`
-/

open Real Finset
open ArithmeticFunction (vonMangoldt moebius)
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius

namespace TernaryGoldbach.MinorArcs

open TernaryGoldbach.Helfgott (eta2)

open Classical in
/-- [H, (6.5)]: `S_{I,2}(α, x) = ∑_{v ≤ V odd} Λ(v) S_I(vα, x/v)`. -/
theorem typeI2_eq_sum (α : ℝ) {x : ℝ} (hx : 0 < x) (U V : ℝ) :
    typeI2 α x U V = ∑ v ∈ Icc 1 ⌊V⌋₊, if Odd v then (Λ v : ℂ) * typeI (v * α) (x / v) U else 0 := by
  unfold typeI2 typeI
  refine sum_congr rfl fun v hv => ?_
  have hv1 : 1 ≤ v := (mem_Icc.1 hv).1
  have hv0 : (0 : ℝ) < v := by exact_mod_cast hv1
  split_ifs with hvo
  · congr 1
    refine sum_congr rfl fun u hu => ?_
    have hu1 : 1 ≤ u := (mem_Icc.1 hu).1
    split_ifs with huo
    · congr 1
      have hsub : Icc 1 ⌊x / v⌋₊ ⊆ Icc 1 ⌊x⌋₊ :=
        Icc_subset_Icc le_rfl (Nat.floor_le_floor (div_le_self hx.le (by exact_mod_cast hv1)))
      rw [← sum_subset hsub]
      · refine sum_congr rfl fun n _ => ?_
        split_ifs
        · congr 2
          · try ring_nf
          · congr 1; field_simp
        · rfl
      · intro n hn hn'
        have hn1 : 1 ≤ n := (mem_Icc.1 hn).1
        have : x / v < n := by
          by_contra h; push Not at h
          exact hn' (mem_Icc.2 ⟨hn1, Nat.le_floor h⟩)
        have hvn : x < v * u * n := by
          rw [div_lt_iff₀ hv0] at this
          have : (1 : ℝ) ≤ u := by exact_mod_cast hu1
          nlinarith
        rw [Helfgott.eta2_eq_zero (fun h => by
          have := h.2; rw [div_lt_one hx] at this; linarith)]
        simp
    · rfl
  · rfl

/-- The approximation of `2vα` induced by `2α = a/q + δ/x`: `2vα = a_v/q_v + δ/(x/v)` with
`q_v = q/(q,v)`, `a_v = a·v/(q,v)`, valid with `Q_v = Q/v` when `qv ≤ Q`. -/
theorem approx2_mul {α x δ Q : ℝ} {a : ℤ} {q : ℕ} (h : Approx2 α x δ a q Q) (hx : 0 < x) {v : ℕ}
    (hv : 1 ≤ v) (hqv : (q : ℝ) * v ≤ Q) :
    Approx2 (v * α) (x / v) δ (a * (v / Nat.gcd q v : ℕ)) (q / Nat.gcd q v) (Q / v) := by
  obtain ⟨hq, hcop, ⟨k, h2α⟩, hδQ, hqQ⟩ := h
  have hv0 : (0 : ℝ) < v := by exact_mod_cast hv
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  set g := Nat.gcd q v
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hq
  obtain ⟨q', hq'⟩ : g ∣ q := Nat.gcd_dvd_left q v
  obtain ⟨v', hv'⟩ : g ∣ v := Nat.gcd_dvd_right q v
  have hqd : q / g = q' := by rw [hq', Nat.mul_div_cancel_left _ hg]
  have hvd : v / g = v' := by rw [hv', Nat.mul_div_cancel_left _ hg]
  have hcop' : Nat.Coprime q' v' := by
    have := Nat.coprime_div_gcd_div_gcd (m := q) (n := v) hg
    rwa [hqd, hvd] at this
  rw [hqd, hvd]
  have hq'1 : 1 ≤ q' := Nat.pos_of_ne_zero (by rintro rfl; simp at hq'; omega)
  have hg0 : (0 : ℝ) < g := by exact_mod_cast hg
  have hq'0 : (0 : ℝ) < q' := by exact_mod_cast hq'1
  have hq'q : (q' : ℝ) ≤ q := by
    rw [hq']; push_cast; nlinarith [show (1 : ℝ) ≤ g by exact_mod_cast hg]
  refine ⟨hq'1, ?_, ⟨v * k, ?_⟩, ?_, ?_⟩
  · -- `(a v', q') = 1`.
    have h1 : IsCoprime a (q' : ℤ) := by
      have : (q' : ℤ) ∣ q := ⟨g, by rw [hq']; push_cast; ring⟩
      exact hcop.of_isCoprime_of_dvd_right this
    have h2 : IsCoprime ((v' : ℕ) : ℤ) (q' : ℤ) :=
      Nat.isCoprime_iff_coprime.2 hcop'.symm
    exact h1.mul_left h2
  · -- `2vα = a v'/q' + δ/(x/v) + vk`.
    have : (a : ℝ) * v' / q' = a * v / q := by
      rw [hq', hv']; push_cast; field_simp
    push_cast
    rw [this]
    have h2 := congrArg (fun t => (v : ℝ) * t) h2α
    rw [div_div_eq_mul_div]
    field_simp at h2 ⊢
    linarith
  · have hQ0 : 0 < Q := lt_of_lt_of_le (by positivity) hqv
    rw [abs_div, abs_of_pos hx, div_le_div_iff₀ hx (by positivity), one_mul] at hδQ
    rw [abs_div, abs_of_pos (div_pos hx hv0), div_le_div_iff₀ (div_pos hx hv0) (by positivity),
      one_mul]
    have : |δ| * (q' * (Q / v)) ≤ |δ| * (q * Q) / v := by
      rw [show |δ| * (q' * (Q / v)) = |δ| * (q' * Q) / v by ring]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq'q hQ0.le) (abs_nonneg _)) hv0.le
    calc |δ| * (q' * (Q / v)) ≤ |δ| * (q * Q) / v := this
      _ ≤ x / v := div_le_div_of_nonneg_right hδQ hv0.le
  · rw [le_div_iff₀ hv0]; nlinarith

open Classical in
/-- [H, (6.6)–(6.8)]: for `qV ≤ Q`, applying Lemma 4.2.2 to each `S_I(vα, x/v)`:
`|S_{I,2}| ≤ ∑_{v ≤ V odd} Λ(v) B_v`, where `B_v` is (4.30) + (4.31) (if `|δ| ≤ 1/2c₂`) or
(4.30) + (4.32) (if `|δ| ≥ 1/2c₂`) for `x/v`, `q_v = q/(q,v)`, `Q/v`. -/
theorem typeI2_le_sum {α x δ Q U V : ℝ} {a : ℤ} {q : ℕ} (h : Approx2 α x δ a q Q) (hx : 0 < x)
    (hqV : q * V ≤ Q) (hQV : 16 * V ≤ Q) (hU : 1 ≤ U) (hV : 1 ≤ V) (hUV : U * V ≤ x) :
    (|δ| ≤ 1 / (2 * c₂) → ‖typeI2 α x U V‖ ≤ ∑ v ∈ Icc 1 ⌊V⌋₊, if Odd v then
        (Λ v : ℝ) * (bound_4_30 (x / v) δ (q / Nat.gcd q v) U +
          bound_4_31 (x / v) (q / Nat.gcd q v) U) else 0) ∧
    (1 / (2 * c₂) ≤ |δ| → ∀ ε, 0 < ε → ε ≤ 1 → ‖typeI2 α x U V‖ ≤ ∑ v ∈ Icc 1 ⌊V⌋₊, if Odd v then
        (Λ v : ℝ) * (bound_4_30 (x / v) δ (q / Nat.gcd q v) U +
          bound_4_32 (x / v) δ (q / Nat.gcd q v) U (Q / v) ε) else 0) := by
  have hper : ∀ v ∈ Icc 1 ⌊V⌋₊, Approx2 (v * α) (x / v) δ (a * (v / Nat.gcd q v : ℕ))
      (q / Nat.gcd q v) (Q / v) ∧ 16 ≤ Q / v ∧ U ≤ x / v := by
    intro v hv
    have hv1 := (mem_Icc.1 hv).1
    have hv0 : (0 : ℝ) < v := by exact_mod_cast hv1
    have hvV : (v : ℝ) ≤ V := (Nat.cast_le.2 (mem_Icc.1 hv).2).trans (Nat.floor_le (by linarith))
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    refine ⟨approx2_mul h hx hv1 (le_trans (mul_le_mul_of_nonneg_left hvV hq0) hqV), ?_, ?_⟩
    · rw [le_div_iff₀ hv0]; nlinarith
    · rw [le_div_iff₀ hv0]; nlinarith
  have key : ∀ (B : ℕ → ℝ), (∀ v ∈ Icc 1 ⌊V⌋₊, ‖typeI (v * α) (x / v) U‖ ≤ B v) →
      ‖typeI2 α x U V‖ ≤ ∑ v ∈ Icc 1 ⌊V⌋₊, if Odd v then (Λ v : ℝ) * B v else 0 := by
    intro B hB
    rw [typeI2_eq_sum α hx]
    refine (norm_sum_le _ _).trans (sum_le_sum fun v hv => ?_)
    split_ifs
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact mul_le_mul_of_nonneg_left (hB v hv) ArithmeticFunction.vonMangoldt_nonneg
    · simp
  refine ⟨fun hδ => key _ fun v hv => ?_, fun hδ ε hε hε1 => key _ fun v hv => ?_⟩
  · obtain ⟨hA, hQ, hUx⟩ := hper v hv
    exact ((lemma_4_2_2 hA hQ hU hUx).1 (Or.inl hδ))
  · obtain ⟨hA, hQ, hUx⟩ := hper v hv
    exact ((lemma_4_2_2 hA hQ hU hUx).2 hδ ε hε hε1)

end TernaryGoldbach.MinorArcs


