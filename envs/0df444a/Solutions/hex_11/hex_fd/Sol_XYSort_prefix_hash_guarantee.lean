-- Prove2me | solution 1 for XYSort.prefix_hash_guarantee
-- status  : ACCEPTED   (prove)
-- author  : @orz
-- created : 2026-12-15T21:02:42.554825+00:00
-- url     : https://prove2.me/submissions/3d8af397-05ca-46c6-a15d-1cf30afc0236

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.ModEq

open Filter Finset

namespace XYSort

def prefixBits (D t a : ℕ) := a / 2^(D-t)
def lcp (D a b : ℕ) := Nat.findGreatest (fun t => prefixBits D t a = prefixBits D t b) D
def thirdShift (D : ℕ) := 2^D / 3

theorem prefixBits_mono (D t : ℕ) : Monotone (prefixBits D t) :=
  fun _ _ h => Nat.div_le_div_right h

theorem prefixBits_shorten {D r t a b : ℕ} (hrt : r ≤ t) (ht : t ≤ D)
    (eq : prefixBits D t a = prefixBits D t b) : prefixBits D r a = prefixBits D r b := by
  unfold prefixBits at *
  rw [show D-r = (D-t)+(t-r) by omega,Nat.pow_add,← Nat.div_div_eq_div_mul,
    ← Nat.div_div_eq_div_mul,eq]

theorem lcp_le (D a b : ℕ) : lcp D a b ≤ D := Nat.findGreatest_le D

theorem lcp_eq {D a b : ℕ} (ha : a < 2^D) (hb : b < 2^D) :
    prefixBits D (lcp D a b) a = prefixBits D (lcp D a b) b := by
  apply Nat.findGreatest_spec (P := fun t => prefixBits D t a = prefixBits D t b) (Nat.zero_le D)
  simp [prefixBits,Nat.div_eq_of_lt ha,Nat.div_eq_of_lt hb]

theorem le_lcp {D t a b : ℕ} (ht : t ≤ D) (eq : prefixBits D t a = prefixBits D t b) :
    t ≤ lcp D a b :=
  Nat.le_findGreatest (P := fun t => prefixBits D t a = prefixBits D t b) ht eq

theorem shifted_fits {d a : ℕ} (ha : a < 2^d) : a + thirdShift (d+3) < 2^(d+3) := by
  unfold thirdShift
  rw [Nat.pow_add]
  omega

private theorem pow_two_mod_three (n : ℕ) : ∃ k : ℕ, 2^n = 3*k+1 ∨ 2^n = 3*k+2 := by
  induction n with
  | zero => exact ⟨0,Or.inl rfl⟩
  | succ n ih =>
    obtain ⟨k,h|h⟩ := ih
    · exact ⟨2*k,Or.inr (by rw [Nat.pow_succ,h]; omega)⟩
    · exact ⟨2*k+1,Or.inl (by rw [Nat.pow_succ,h]; omega)⟩

/-- At every dyadic width w ≥ 8, the shifted boundaries are separated from
the original boundaries by at least w/4 in both directions. -/
private theorem shift_separation {D u : ℕ} (hu : u ≤ D) (hw : 8 ≤ 2^u) :
    let w := 2^u
    let s := thirdShift D
    ∃ k : ℕ, 4*(k*w) + w ≤ 4*s ∧ 4*s + w ≤ 4*(k*w+w) := by
  dsimp only [thirdShift]
  obtain ⟨k,hk⟩ := pow_two_mod_three (D-u)
  have eq : 2^D = 2^(D-u) * 2^u := by rw [← Nat.pow_add,Nat.sub_add_cancel hu]
  refine ⟨k,?_⟩
  rcases hk with h|h <;> rw [h,Nat.add_mul,Nat.mul_assoc] at eq <;> omega

private theorem common_interval {D u a b : ℕ} (hu : u ≤ D) (hw : 8 ≤ 2^u)
    (hab : a < b) (hd : 4*(b-a) < 2^u) :
    a / 2^u = b / 2^u ∨ (a + thirdShift D) / 2^u = (b + thirdShift D) / 2^u := by
  let w := 2^u
  let s := thirdShift D
  let m := b / w
  obtain ⟨k,hlo,hhi⟩ := shift_separation hu hw
  change 4*(k*w)+w ≤ 4*s at hlo
  change 4*s+w ≤ 4*(k*w+w) at hhi
  have hmono : a / w ≤ b / w := Nat.div_le_div_right hab.le
  rcases hmono.eq_or_lt with h|h
  · exact Or.inl h
  right
  have ha : a < m * w := (Nat.div_lt_iff_lt_mul (by omega : 0 < w)).mp h
  have hb : m * w ≤ b := Nat.div_mul_le_self _ _
  have ha' : (m+k) * w ≤ a+s := by rw [Nat.add_mul]; omega
  have hb' : b+s < (m+k+1) * w := by rw [Nat.succ_mul,Nat.add_mul]; omega
  exact (Nat.div_eq_of_lt_le ha' (by omega : a+s < (m+k+1)*w)).trans
    (Nat.div_eq_of_lt_le (by omega : (m+k)*w ≤ b+s) hb').symm

theorem log_gap_lt {D t a b : ℕ} (hab : a < b)
    (eq : prefixBits D t a = prefixBits D t b) :
    Nat.log 2 (b-a) < D-t := by
  apply Nat.log_lt_of_lt_pow (by omega)
  let w := 2^(D-t)
  have hm := Nat.div_mul_le_self a w
  have hu := Nat.lt_div_mul_add (a := b) (b := w) (Nat.pow_pos (by decide))
  change a / w = b / w at eq
  rw [eq] at hm
  omega


/-- Equation (5). Use the longer of the two common prefixes. The width of
its dyadic interval determines the true scale up to three possibilities. -/
theorem prefix_scale {d a b : ℕ} (hab : a < b) (hb : b < 2^d) :
    let D := d+3
    let s := thirdShift D
    let t := max (lcp D a b) (lcp D (a+s) (b+s))
    let h := Nat.log 2 (b-a)
    a+s < 2^D ∧ b+s < 2^D ∧ D-t ∈ ({h+1,h+2,h+3} : Finset ℕ) := by
  intro D s t h
  have ha' : a+s < 2^D := shifted_fits (hab.trans hb)
  have hb' : b+s < 2^D := shifted_fits hb
  refine ⟨ha',hb',?_⟩
  have hu : h+3 ≤ D := by
    have : h < d := Nat.log_lt_of_lt_pow (by omega : b-a ≠ 0) (by omega)
    omega
  have hd : 4*(b-a) < 2^(h+3) := by
    have ht : b-a < 2^(h+1) := Nat.lt_pow_succ_log_self (by decide) _
    rw [Nat.pow_add] at ht ⊢
    omega
  have hw : 8 ≤ 2^(h+3) := by
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ h+3 by omega)
  have ht : D - (h+3) ≤ t := by
    have e : D - (D - (h+3)) = h+3 := by omega
    rcases common_interval hu hw hab hd with eq|eq
    · apply le_trans _ (le_max_left _ _)
      exact le_lcp (Nat.sub_le _ _) (by simpa only [prefixBits,e] using eq)
    · apply le_trans _ (le_max_right _ _)
      exact le_lcp (Nat.sub_le _ _) (by simpa only [prefixBits,e] using eq)
  have lo : h < D - lcp D a b :=
    log_gap_lt hab (lcp_eq (by omega) (by omega))
  have ls : h < D - lcp D (a+s) (b+s) := by
    simpa only [Nat.add_sub_add_right] using
      log_gap_lt (Nat.add_lt_add_right hab s) (lcp_eq ha' hb')
  simp only [Finset.mem_insert,Finset.mem_singleton]
  omega

end XYSort

namespace XYSort
def ell (n : ℕ) := Nat.clog 2 (2*n)

theorem eventually_polylog (C j : ℕ) (hc : 0 < C) :
    ∀ᶠ n : ℕ in atTop, C * (ell n)^j ≤ n := by
  have lim := tendsto_pow_const_div_const_pow_of_one_lt j (show (1:ℝ) < 2 by norm_num)
  obtain ⟨k,hk⟩ := eventually_atTop.mp (lim.eventually
    (gt_mem_nhds (by positivity : (0:ℝ) < 1/(4*(C:ℝ)))))
  filter_upwards [eventually_ge_atTop (2^k)] with n hn
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
  have he : k ≤ ell n := by
    rw [← Nat.clog_pow 2 k (by decide)]
    exact Nat.clog_mono_right 2 (by omega)
  have h := hk (ell n) he
  change (ell n:ℝ)^j / (2:ℝ)^(ell n) < 1/(4*(C:ℝ)) at h
  rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul] at h
  have hh : (ell n)^j * (4*C) < 2^(ell n) := by exact_mod_cast h
  have ht : 1 < 2*n := by omega
  have hpow : 2^(ell n) < 2*n*2 := by
    have h0 : 0 < ell n := Nat.clog_pos (by decide) ht
    have q : ell n = (ell n).pred+1 := (Nat.succ_pred_eq_of_pos h0).symm
    rw [q,pow_succ]
    exact Nat.mul_lt_mul_of_pos_right (Nat.pow_pred_clog_lt_self (by decide) ht) (by decide)
  have eq : (ell n)^j * (4*C) = 4 * (C * (ell n)^j) := by ring
  omega
end XYSort


namespace XYSort.PrefixHash
open Finset Filter

variable {D M n : ℕ} {P : Finset ℕ}

/-- Each of the 40 coordinates is an independent choice from the prime list.
Duplicates are allowed. -/
abbrev Tape (P : Finset ℕ) := Fin 40 → P

def key (x : Tape P) (v : ℕ) : Fin 40 → ℕ := fun i => v % (x i).val

/-- Failure simultaneously over all pairs, without fixing a query order. -/
def collisions {ι : Type} [Fintype ι] (P : Finset ℕ) (f : ι → ℕ) : Finset (Tape P) :=
  univ.filter fun x => ∃ i j, f i ≠ f j ∧ key x (f i) = key x (f j)

theorem no_collision {ι : Type} [Fintype ι] {f : ι → ℕ} {x : Tape P}
    (hx : x ∉ collisions P f) (i j : ι) :
    key x (f i) = key x (f j) ↔ f i = f j := by
  refine ⟨fun he => by_contra fun h => hx (mem_filter.mpr ⟨mem_univ _,i,j,h,he⟩),congrArg _⟩

/-- Distinct prime factors of a nonzero D-bit number contribute at least
a factor of two each. -/
theorem prime_factor_count {v : ℕ} (hv : 0 < v) (hd : v < 2^D) :
    v.primeFactors.card ≤ D := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ = ∏ _ ∈ v.primeFactors, 2 := (prod_const _).symm
    _ ≤ ∏ p ∈ v.primeFactors, p :=
      prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ v := Nat.le_of_dvd hv (Nat.prod_primeFactors_dvd v)
    _ ≤ _ := hd.le

theorem colliding_primes {a b : ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    (ha : a < 2^D) (hb : b < 2^D) (hne : a ≠ b) :
    ((univ : Finset P).filter fun p => a % p.val = b % p.val).card ≤ D := by
  have bound (u v : ℕ) (hlt : u < v) (hv : v < 2^D) :
      ((univ : Finset P).filter fun p => u % p.val = v % p.val).card ≤ D := by
    have hd := Nat.sub_pos_of_lt hlt
    refine le_trans ?_ (prime_factor_count hd ((Nat.sub_le v u).trans_lt hv))
    apply card_le_card_of_injOn Subtype.val
    · intro p h
      exact Nat.mem_primeFactors.mpr
        ⟨hp _ p.property,(Nat.modEq_iff_dvd' hlt.le).mp (mem_filter.mp h).2,hd.ne'⟩
    · exact fun _ _ _ _ h => Subtype.ext h
  rcases lt_or_gt_of_ne hne with h | h
  · exact bound a b h hb
  · simpa only [eq_comm] using bound b a h ha

/-- A union bound over all ordered pairs of keys. -/
theorem collision_count {ι : Type} [Fintype ι] (f : ι → ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p) (hf : ∀ i, f i < 2^D) :
    (collisions P f).card ≤ (Fintype.card ι)^2 * D^40 := by
  classical
  let bad := fun i j => univ.filter fun x : Tape P => f i ≠ f j ∧ key x (f i) = key x (f j)
  have one (i j) : (bad i j).card ≤ D^40 := by
    by_cases he : f i = f j
    · simp [bad,he]
    let S := (univ : Finset P).filter fun p => f i % p.val = f j % p.val
    have sub : bad i j ⊆ Fintype.piFinset (fun _ : Fin 40 => S) := by
      intro x hx
      exact Fintype.mem_piFinset.mpr fun k =>
        mem_filter.mpr ⟨mem_univ _,congrFun (mem_filter.mp hx).2.2 k⟩
    apply (card_le_card sub).trans
    rw [Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin]
    exact Nat.pow_le_pow_left (colliding_primes hp (hf i) (hf j) he) _
  have sub : collisions P f ⊆ univ.biUnion (fun i => univ.biUnion (bad i)) := by
    intro x hx
    obtain ⟨hu,i,j,hne,he⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr
      ⟨j,mem_univ _,mem_filter.mpr ⟨hu,hne,he⟩⟩⟩
  calc
    _ ≤ ∑ i, ∑ j, (bad i j).card := (card_le_card sub).trans
      (card_biUnion_le.trans (sum_le_sum fun _ _ => card_biUnion_le))
    _ ≤ ∑ _ : ι, ∑ _ : ι, D^40 := sum_le_sum fun i _ => sum_le_sum fun j _ => one i j
    _ = _ := by simp [pow_two,Nat.mul_assoc]

theorem collision_bound (f : Fin M → ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (hf : ∀ i, f i < 2^D) :
    ((collisions P f).card : ℝ) / Fintype.card (Tape P) ≤
      (M:ℝ)^2 * ((D:ℝ) / P.card)^40 := by
  have h := collision_count f hp hf
  rw [Fintype.card_fin] at h
  rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,Nat.cast_pow,
    div_pow,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

/-- All primes in [n, floor(n^(3/2))]. -/
def primes (n : ℕ) := (Icc n (Nat.sqrt (n^3))).filter Nat.Prime

theorem primes_prime (p : ℕ) (hp : p ∈ primes n) : Nat.Prime p := (mem_filter.mp hp).2

/-- The full prime power dividing the central binomial coefficient is at
most 2m for each prime. The coefficient itself is at least 2^m. -/
private theorem central_count {m L : ℕ} (hm : 4 ≤ m) (hL : 2*m ≤ 2^L) :
    m ≤ L * (Nat.centralBinom m).primeFactors.card := by
  have hm' : 0 < 2*m := by omega
  have low : 2^m ≤ Nat.centralBinom m := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^m)
    calc
      2^m * 2^m = 4^m := by rw [← mul_pow]; rfl
      _ ≤ m * Nat.centralBinom m := (Nat.four_pow_lt_mul_centralBinom m hm).le
      _ ≤ _ := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ ≤ _ := low
    _ = ∏ p ∈ (Nat.centralBinom m).primeFactors, p ^ (Nat.centralBinom m).factorization p :=
      Nat.prod_primeFactors_pow_factorization (Nat.centralBinom_ne_zero m)
    _ ≤ ∏ _ ∈ (Nat.centralBinom m).primeFactors, 2^L := by
      apply prod_le_prod (fun _ _ => Nat.zero_le _)
      intro p _
      rw [Nat.centralBinom_eq_two_mul_choose]
      exact (Nat.pow_factorization_choose_le hm').trans hL
    _ = _ := by rw [prod_const,pow_mul]

/-- A concrete interval lower bound, obtained from the central binomial
coefficient without a prime number theorem. Primes below n account for at
most n of its distinct factors. -/
theorem prime_list_lower (hn : 8 ≤ n) (hlarge : 144 * (ell n)^2 ≤ n) :
    n^3 ≤ (12 * ell n * (primes n).card)^2 := by
  let u := Nat.sqrt (n^3)
  let m := u / 2
  have hn0 : 0 < n := by omega
  have hu : n ≤ u := Nat.le_sqrt.mpr
    (by rw [← sq]; exact Nat.pow_le_pow_right hn0 (by decide))
  have hm : 4 ≤ m := by unfold m; omega
  have hmu : 2*m ≤ u := Nat.mul_div_le _ _
  have htop : u ≤ n^2 := by
    apply (Nat.pow_le_pow_iff_left (show 2 ≠ 0 by decide)).mp
    rw [sq u,pow_two (n^2),← pow_add]
    exact (Nat.sqrt_le _).trans (Nat.pow_le_pow_right hn0 (by decide))
  have hell : n ≤ 2^ell n := (show n ≤ 2*n by omega).trans (Nat.le_pow_clog (by decide) _)
  have hcnt : m ≤ 2*ell n * (Nat.centralBinom m).primeFactors.card := by
    apply central_count hm
    rw [Nat.mul_comm 2 (ell n),pow_mul]
    exact (hmu.trans htop).trans (Nat.pow_le_pow_left hell 2)
  have sub : (Nat.centralBinom m).primeFactors ⊆ range n ∪ primes n := by
    intro p hp
    by_cases h : p < n
    · exact mem_union_left _ (mem_range.mpr h)
    obtain ⟨pp,pd,hz⟩ := Nat.mem_primeFactors.mp hp
    have hle : p ≤ 2*m := by
      by_contra! hlt
      have pos := pp.factorization_pos_of_dvd hz pd
      rw [Nat.centralBinom_eq_two_mul_choose,Nat.factorization_choose_eq_zero_of_lt hlt] at pos
      omega
    exact mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨le_of_not_gt h,hle.trans hmu⟩,pp⟩)
  have hc := (card_le_card sub).trans (card_union_le _ _)
  rw [card_range] at hc
  have bound : m ≤ 2*ell n*(n+(primes n).card) := hcnt.trans (Nat.mul_le_mul_left _ hc)
  have absorb : 12*ell n*n ≤ u := by
    apply Nat.le_sqrt.mpr
    calc
      _ = 144*(ell n)^2*n^2 := by ring
      _ ≤ n*n^2 := Nat.mul_le_mul_right _ hlarge
      _ = _ := by ring
  have hs : u+1 ≤ 3*m := by unfold m at *; omega
  have enough : u+1 ≤ 12 * ell n * (primes n).card := by
    linarith only [hs,absorb,bound]
  exact (Nat.lt_succ_sqrt' _).le.trans (Nat.pow_le_pow_left enough _)

theorem eventually_prime_list_lower :
    ∀ᶠ n : ℕ in atTop, n^3 ≤ (12 * ell n * (primes n).card)^2 := by
  filter_upwards [eventually_ge_atTop 8,eventually_polylog 144 2 (by decide)] with n hn he
  exact prime_list_lower hn he

private theorem collision_numeric {C L : ℕ} (hn : 0 < n) (he : 0 < ell n)
    (hD : D ≤ C*n*ell n) (hM : M ≤ n^4)
    (hp : n^3 ≤ (12 * ell n * L)^2) (hl : (12*C)^40 * (ell n)^80 ≤ n) :
    M^2 * D^40 * n^8 ≤ L^40 := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (12 * ell n)^40)
  calc
    _ ≤ (12 * ell n)^40 * ((n^4)^2 * (C*n*ell n)^40 * n^8) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul (Nat.pow_le_pow_left hM _) (Nat.pow_le_pow_left hD _)))
    _ = ((12*C)^40 * (ell n)^80) * n^56 := by ring
    _ ≤ n * n^56 := Nat.mul_le_mul_right _ hl
    _ = n^57 := by ring
    _ ≤ n^60 := Nat.pow_le_pow_right hn (by decide)
    _ = (n^3)^20 := by ring
    _ ≤ ((12 * ell n * L)^2)^20 := Nat.pow_le_pow_left hp _
    _ = _ := by ring

/-- The fixed family may contain every prefix of all n² values in both
representations. These bounds hold uniformly in the values of the entries. -/
theorem eventually_collision_bound (C : ℕ) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ {D : ℕ} {ι : Type} [Fintype ι] (f : ι → ℕ),
      D ≤ C*n*ell n → Fintype.card ι ≤ 2*n^2*(D+1) → (∀ i, f i < 2^D) →
      ((collisions (primes n) f).card : ℝ) / Fintype.card (Tape (primes n)) ≤
        1 / (n:ℝ)^8 := by
  filter_upwards [eventually_ge_atTop 8,eventually_prime_list_lower,
    eventually_polylog (2*(C+1)) 1 (by positivity),
    eventually_polylog ((12*C)^40) 80 (by positivity)] with n hn hp he hl
  intro D ι inst f hD hM hf
  have hn' : 0 < n := by omega
  have he' : 0 < ell n := Nat.clog_pos (by decide) (by omega)
  have hcard : 0 < (primes n).card := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at hp
    exact (by positivity : 0 < n^3).not_ge hp
  have hδ : D+1 ≤ (C+1)*n*ell n := by
    have h1 : 1 ≤ n*ell n := Nat.mul_pos hn' he'
    rw [Nat.add_mul,one_mul,Nat.add_mul]
    exact Nat.add_le_add hD h1
  rw [pow_one] at he
  have hm : Fintype.card ι ≤ n^4 := by
    calc
      _ ≤ _ := hM
      _ ≤ 2*n^2*((C+1)*n*ell n) := Nat.mul_le_mul_left _ hδ
      _ = 2*(C+1)*ell n * n^3 := by ring
      _ ≤ n*n^3 := Nat.mul_le_mul_right _ he
      _ = _ := by ring
  have hc := Nat.mul_le_mul_right (n^8) (collision_count f (primes_prime (n := n)) hf)
  have h := hc.trans (collision_numeric hn' he' hD hm hp hl)
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul]
  exact_mod_cast h

/-- Prefix of one of the two D-bit representations, including the empty
prefix when t = 0. -/
def representedPrefix (D : ℕ) (shift : Bool) (t v : ℕ) : ℕ :=
  prefixBits D t (if shift then v + thirdShift D else v)

theorem eventually_primes_nonempty : ∀ᶠ n : ℕ in atTop, (primes n).Nonempty := by
  filter_upwards [eventually_prime_list_lower,eventually_ge_atTop 1] with n hp hn
  by_contra h
  rw [not_nonempty_iff_eq_empty.mp h,card_empty,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at hp
  exact (Nat.pow_pos (show 0 < n by omega)).not_ge hp

/-- Section 6.2. Once the n² integers are fixed, a single tape tests every
same-length prefix pair in both representations, hence also any adaptive
sequence of such tests, outside a set of probability at most n⁻⁸. -/
theorem eventually_prefixes (C : ℕ) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ {d : ℕ} (v : Fin n × Fin n → ℕ),
      d+3 ≤ C*n*ell n → (∀ p, v p < 2^d) →
      ∃ bad : Finset (Tape (primes n)),
        (bad.card : ℝ) / Fintype.card (Tape (primes n)) ≤ 1 / (n:ℝ)^8 ∧
        ∀ x ∉ bad, ∀ (shift : Bool) (t : ℕ), t ≤ d+3 → ∀ p q,
          key x (representedPrefix (d+3) shift t (v p)) =
            key x (representedPrefix (d+3) shift t (v q)) ↔
          representedPrefix (d+3) shift t (v p) =
            representedPrefix (d+3) shift t (v q) := by
  filter_upwards [eventually_collision_bound C hC] with n h
  intro d v hD hv
  let I := Bool × (Fin n × Fin n) × Fin (d+3+1)
  let f := fun i : I => representedPrefix (d+3) i.1 i.2.2.val (v i.2.1)
  have hM : Fintype.card I ≤ 2*n^2*(d+3+1) := by
    simp [I,Fintype.card_prod,pow_two,mul_assoc]
  have hf (i : I) : f i < 2^(d+3) := by
    unfold f representedPrefix prefixBits
    refine (Nat.div_le_self _ _).trans_lt ?_
    split
    · exact shifted_fits (hv _)
    · exact (hv _).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨collisions (primes n) f,h f hD hM hf,?_⟩
  intro x hx shift t ht p q
  exact no_collision hx (shift,p,⟨t,Nat.lt_succ_of_le ht⟩) (shift,q,⟨t,Nat.lt_succ_of_le ht⟩)

end XYSort.PrefixHash

theorem solution (C : ℕ) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop,
      let primes := (Icc n (Nat.sqrt (n^3))).filter Nat.Prime
      primes.Nonempty ∧ ∀ (d : ℕ) (v : Fin n × Fin n → ℕ),
        d+3 ≤ C*n*Nat.clog 2 (2*n) → (∀ p, v p < 2^d) →
        ∃ bad : Finset (Fin 40 → ↥primes),
          (bad.card : ℝ) / Fintype.card (Fin 40 → ↥primes) ≤ 1 / (n:ℝ)^8 ∧
          ∀ x ∉ bad, ∀ (shift : Bool) (t : ℕ), t ≤ d+3 → ∀ p q,
            let pref := fun i => (if shift then v i + 2^(d+3)/3 else v i) / 2^(d+3-t)
            (fun j => pref p % (x j).val) = (fun j => pref q % (x j).val) ↔
            pref p = pref q := by
  filter_upwards [XYSort.PrefixHash.eventually_primes_nonempty,
    XYSort.PrefixHash.eventually_prefixes C hC] with n hn hf
  exact ⟨hn, fun d v => @hf d v⟩
