-- Prove2me | Definitions.hex_0f.hex_63.Def_BQP_J
-- name    : BQP_J
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T14:19:37.68209+00:00
-- url     : https://prove2.me/theorems/0f630f0b-e6a5-5d54-8129-402c9bdf3434
-- title:
--   QPTAS: DP state bits and state count
-- statement:
--   Counting bounds for the dynamic program of Section 4.5 (Lemma 4.5 and its consequences).
--
--   Let $n$ be the number of size classes of the rounded instance with accuracy parameter $k$ ($\varepsilon=1/(5k)$), let $N$ be the number of jobs, and let $L$ be the input length. Then:
--
--   1. The number of classes satisfies $n\le C\,k\,(\log_2N+\log_2k+1)$, because the class sizes are distinct values $\sigma(1+\varepsilon)^e$ with a bounded exponent $e$.
--   2. Every reachable DP state, and the global data (probabilities and class list), has bit length at most $C\,\big((N+1)(k+1)(L+1)\big)^e$ for fixed constants $C,e$.
--   3. The number of reachable DP states is at most
--   $$C\,\big((N+1)(k+1)\big)^e\,\big(N+n(5k+1)\big)^{n(5k+1)}\,(N+1)^n.$$
--   The reason is the window property: at a fixed decision time $t$, every machine release lies in one of at most $n(5k+1)$ grid points.
--
--   Together with the class bound, these give the quasi-polynomial running time of Theorem 1.1.
-- source:
--   Junho Hwang, A QPTAS for Stochastic Scheduling of Bernoulli Jobs, STOC 2027 submission #427, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/427.pdf, Sections 2-4 and proof of Theorem 1.1 (pp. 6-14)

import Definitions.hex_18.hex_36.Def_BQP_H
section

open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

namespace BernoulliQPTAS.Scheduling
namespace QP
namespace J

variable {N m : ℕ}

theorem lt_two_pow_natBits (n : ℕ) : n < 2 ^ natBits n := by
  unfold natBits; rw [Nat.log2_eq_log_two]
  exact Nat.lt_pow_succ_log_self (by norm_num) n

theorem natBits_le_of_lt {n b : ℕ} (hb : 1 ≤ b) (h : n < 2 ^ b) : natBits n ≤ b := by
  unfold natBits; rw [Nat.log2_eq_log_two]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp; omega
  · have := Nat.log_lt_of_lt_pow (b := 2) (by omega) h; omega

theorem natBits_add_le (a b : ℕ) : natBits (a + b) ≤ natBits a + natBits b := by
  apply natBits_le_of_lt (by have := natBits_pos a; omega)
  have h1 := lt_two_pow_natBits a
  have h2 := lt_two_pow_natBits b
  have h3 : 2 ^ natBits a + 2 ^ natBits b ≤ 2 ^ (natBits a + natBits b) := by
    rw [pow_add]
    have : 2 ≤ 2 ^ natBits a := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ natBits a := Nat.pow_le_pow_right (by norm_num) (natBits_pos a)
    have : 2 ≤ 2 ^ natBits b := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ natBits b := Nat.pow_le_pow_right (by norm_num) (natBits_pos b)
    nlinarith
  omega

theorem natBits_one : natBits 1 = 1 := by decide

theorem natBits_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    natBits (∑ i ∈ s, f i) ≤ ∑ i ∈ s, natBits (f i) + 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [natBits]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have := natBits_add_le (f a) (∑ i ∈ s, f i); omega

theorem natBits_prod_le {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    natBits (∏ i ∈ s, f i) ≤ ∑ i ∈ s, natBits (f i) + 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [natBits_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have := natBits_mul_le (f a) (∏ i ∈ s, f i); omega

theorem natBits_pow_le (a e : ℕ) : natBits (a ^ e) ≤ e * natBits a + 1 := by
  induction e with
  | zero => simp [natBits_one]
  | succ e ih =>
    rw [pow_succ]; have := natBits_mul_le (a ^ e) a; rw [Nat.succ_mul]; omega

theorem ratBits_pow_le (a : ℚ) (e : ℕ) : ratBits (a ^ e) ≤ e * ratBits a + 2 := by
  induction e with
  | zero => simp [ratBits, natBits_one]
  | succ e ih =>
    rw [pow_succ]; have := ratBits_mul_le (a ^ e) a; rw [Nat.succ_mul]; omega

theorem abs_le_num (q : ℚ) : |q| ≤ (q.num.natAbs : ℚ) := by
  have hd : (1 : ℚ) ≤ q.den := by exact_mod_cast q.den_pos
  have hq : |q| * q.den = (q.num.natAbs : ℚ) := by
    have h0 : q * q.den = q.num := Rat.mul_den_eq_num q
    rw [Nat.cast_natAbs, Int.cast_abs, ← h0, abs_mul, abs_of_pos (by positivity : (0 : ℚ) < q.den)]
  nlinarith [abs_nonneg q]

theorem sum_le_prod_succ {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∑ i ∈ s, f i ≤ ∏ i ∈ s, (f i + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have : 1 ≤ ∏ i ∈ s, (f i + 1) := Finset.one_le_prod' (fun i _ => by omega)
    nlinarith

theorem sum_mul_den_int {ι : Type*} (s : Finset ι) (f : ι → ℚ) :
    ∃ z : ℤ, (∑ i ∈ s, f i) * ((∏ i ∈ s, (f i).den : ℕ) : ℚ) = z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨(f a).num * (∏ i ∈ s, (f i).den : ℕ) + (f a).den * z, ?_⟩
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    push_cast
    have hfa : f a * ((f a).den : ℚ) = (f a).num := Rat.mul_den_eq_num (f a)
    push_cast at hz
    calc (f a + ∑ i ∈ s, f i) * (((f a).den : ℚ) * ∏ i ∈ s, ((f i).den : ℚ))
        = (f a * (f a).den) * ∏ i ∈ s, ((f i).den : ℚ) +
            ((f a).den : ℚ) * ((∑ i ∈ s, f i) * ∏ i ∈ s, ((f i).den : ℚ)) := by ring
      _ = _ := by rw [hfa, hz]

theorem ratBits_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℚ) :
    ratBits (∑ i ∈ s, f i) ≤ 3 * ∑ i ∈ s, ratBits (f i) + 3 := by
  set D := ∏ i ∈ s, (f i).den
  set M := ∏ i ∈ s, ((f i).num.natAbs + 1)
  have hD : 0 < D := Finset.prod_pos (fun i _ => (f i).den_pos)
  have hM : |∑ i ∈ s, f i| ≤ (M : ℚ) := by
    calc |∑ i ∈ s, f i| ≤ ∑ i ∈ s, |f i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ s, ((f i).num.natAbs : ℚ) := Finset.sum_le_sum (fun i _ => abs_le_num _)
      _ = ((∑ i ∈ s, (f i).num.natAbs : ℕ) : ℚ) := by push_cast; rfl
      _ ≤ (M : ℚ) := by exact_mod_cast sum_le_prod_succ s _
  have h := ratBits_le_of_mul _ D M hD (sum_mul_den_int s f) hM
  have h1 := natBits_mul_le M D
  have h2 : natBits M ≤ ∑ i ∈ s, natBits ((f i).num.natAbs + 1) + 1 :=
    natBits_prod_le s (fun i => (f i).num.natAbs + 1)
  have h3 : natBits D ≤ ∑ i ∈ s, natBits ((f i).den) + 1 := natBits_prod_le s (fun i => (f i).den)
  have h4 : ∑ i ∈ s, natBits ((f i).num.natAbs + 1) ≤ ∑ i ∈ s, (natBits ((f i).num.natAbs) + 1) :=
    Finset.sum_le_sum (fun i _ => by have := natBits_add_le ((f i).num.natAbs) 1; rw [natBits_one] at this; omega)
  have h5 : ∑ i ∈ s, (natBits ((f i).num.natAbs) + 1) + 2 * ∑ i ∈ s, natBits ((f i).den) ≤
      3 * ∑ i ∈ s, ratBits (f i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro i _
    have := two_le_ratBits (f i); unfold ratBits at this ⊢; omega
  omega

theorem log_five_mul_le (k : ℕ) (hk : 1 ≤ k) : Nat.log 2 (5 * k) ≤ Nat.log 2 k + 3 := by
  have h1 : k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
  have h2 : 5 * k < 2 ^ (Nat.log 2 k + 4) := by
    rw [pow_add] at h1 ⊢; rw [show 2 ^ 4 = 16 by norm_num]; rw [show 2 ^ 1 = 2 by norm_num] at h1
    omega
  have := Nat.log_lt_of_lt_pow (b := 2) (by omega) h2
  omega

def psz (cs : List (DPClass N)) (c : ℕ) : ℚ := (cs.getD c ⟨0, []⟩).size
def psum (cs : List (DPClass N)) : ℚ := ∑ c ∈ Finset.range cs.length, psz cs c

def Inv (m : ℕ) (cs : List (DPClass N)) (K S0 : ℕ) (s : List ℚ × List ℕ) : Prop :=
  s.1.length = m ∧ s.1.Pairwise (· ≤ ·) ∧ CountsOK cs s.2 ∧ s.2.sum ≤ S0 ∧
  ∀ x ∈ s.1, 0 ≤ x ∧ x ≤ 2 * ((S0 - s.2.sum : ℕ) : ℚ) * psum cs ∧
    (x = 0 ∨ ∃ c < cs.length, ∃ t : ℚ, 0 ≤ t ∧ t ≤ s.1.headD 0 ∧ x = reuseRat (psz cs c) K t)

theorem psz_eq (cs : List (DPClass N)) (c : ℕ) (hc : c < cs.length) : psz cs c = cs[c].size := by
  unfold psz; rw [List.getD_eq_getElem _ _ hc]

theorem psz_pos (cs : List (DPClass N)) (hpos : ∀ cl ∈ cs, 0 < cl.size) (c : ℕ)
    (hc : c < cs.length) : 0 < psz cs c := by
  rw [psz_eq cs c hc]; exact hpos _ (List.getElem_mem hc)

theorem psum_nonneg (cs : List (DPClass N)) (hpos : ∀ cl ∈ cs, 0 < cl.size) : 0 ≤ psum cs :=
  Finset.sum_nonneg (fun c hc => (psz_pos cs hpos c (Finset.mem_range.mp hc)).le)

theorem psz_le_psum (cs : List (DPClass N)) (hpos : ∀ cl ∈ cs, 0 < cl.size) (c : ℕ)
    (hc : c < cs.length) : psz cs c ≤ psum cs :=
  Finset.single_le_sum (f := psz cs) (fun i hi => (psz_pos cs hpos i (Finset.mem_range.mp hi)).le)
    (Finset.mem_range.mpr hc)

theorem reuseRat_ge' (p : ℚ) (hp : 0 < p) (K : ℕ) (hK : 1 ≤ K) (t : ℚ) :
    t + p ≤ reuseRat p K t := by
  have := reuseReal_ge (p : ℝ) (by exact_mod_cast hp) K hK (t : ℝ)
  rw [← reuseRat_cast] at this; exact_mod_cast this

theorem reuseRat_le2 (p : ℚ) (hp : 0 < p) (K : ℕ) (hK : 1 ≤ K) (t : ℚ) :
    reuseRat p K t ≤ t + 2 * p := by
  have := reuseReal_lt (p : ℝ) (by exact_mod_cast hp) K hK (t : ℝ)
  rw [← reuseRat_cast] at this
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h1 : 1 / (K : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hK'
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have : ((reuseRat p K t : ℚ) : ℝ) ≤ ((t + 2 * p : ℚ) : ℝ) := by push_cast; nlinarith
  exact_mod_cast this

theorem reuseRat_mono' (p : ℚ) (hp : 0 < p) (K : ℕ) (hK : 1 ≤ K) {s t : ℚ} (h : s ≤ t) :
    reuseRat p K s ≤ reuseRat p K t := by
  have := reuseReal_mono (p : ℝ) (by exact_mod_cast hp) K hK (by exact_mod_cast h : (s : ℝ) ≤ t)
  rw [← reuseRat_cast, ← reuseRat_cast] at this; exact_mod_cast this

theorem sum_set_add (l : List ℕ) (c x : ℕ) (hc : c < l.length) :
    (l.set c x).sum + l[c] = l.sum + x := by
  induction l generalizing c with
  | nil => simp at hc
  | cons a l ih =>
    cases c with
    | zero => simp; omega
    | succ c =>
      simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ]
      have := ih c (by simpa using hc); omega

theorem countsOK_set (cs : List (DPClass N)) (counts : List ℕ) (h : CountsOK cs counts) (c x : ℕ)
    (hx : x ≤ counts.getD c 0) : CountsOK cs (counts.set c x) := by
  obtain ⟨hl, hle⟩ := h
  refine ⟨by simp [hl], ?_⟩
  intro i h1 h2
  rw [List.getElem_set]
  split_ifs with hi
  · subst hi
    have h1' : c < counts.length := by simpa using h1
    rw [List.getD_eq_getElem _ _ h1'] at hx
    exact le_trans hx (hle c h1' h2)
  · exact hle i (by simpa using h1) h2

theorem headD_mem {l : List ℚ} (h : 0 < l.length) : l.headD 0 ∈ l := by
  cases l with
  | nil => simp at h
  | cons a l => simp

theorem le_of_pairwise_head {l : List ℚ} (hp : l.Pairwise (· ≤ ·)) (h : 0 < l.length) :
    ∀ x ∈ l, l.headD 0 ≤ x := by
  cases l with
  | nil => simp at h
  | cons a l =>
    intro x hx
    simp only [List.headD_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_refl _
    · exact List.rel_of_pairwise_cons hp hx

section Pres
variable (cs : List (DPClass N)) (K S0 : ℕ) (hm : 0 < m) (hK : 1 ≤ K)
  (hpos : ∀ cl ∈ cs, 0 < cl.size)
include hm hK hpos

theorem inv_zsucc (rel : List ℚ) (counts : List ℕ) (hI : Inv m cs K S0 (rel, counts)) (c : ℕ)
    (hc : c < cs.length) (hν : 0 < counts.getD c 0) : Inv m cs K S0 (zsucc rel counts c) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hI
  have hcl : c < counts.length := by rw [h3.1]; exact hc
  have hg : counts.getD c 0 = counts[c] := List.getD_eq_getElem _ _ hcl
  have hsum := sum_set_add counts c (counts.getD c 0 - 1) hcl
  rw [← hg] at hsum
  simp only [zsucc]
  refine ⟨h1, h2, countsOK_set cs counts h3 c _ (by omega), by simp only at h4 ⊢; omega, ?_⟩
  intro x hx
  obtain ⟨hx1, hx2, hx3⟩ := h5 x hx
  refine ⟨hx1, le_trans hx2 ?_, hx3⟩
  have : ((S0 - counts.sum : ℕ) : ℚ) ≤ ((S0 - (counts.set c (counts.getD c 0 - 1)).sum : ℕ) : ℚ) := by
    exact_mod_cast (by omega)
  have := psum_nonneg cs hpos
  simp only at this ⊢
  nlinarith

theorem inv_psucc (rel : List ℚ) (counts : List ℕ) (hI : Inv m cs K S0 (rel, counts)) (c : ℕ)
    (hc : c < cs.length) (hν : 0 < counts.getD c 0) :
    Inv m cs K S0 (psucc K cs rel counts c) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hI
  simp only at h1 h2 h4 h5
  have hcl : c < counts.length := by rw [h3.1]; exact hc
  have hg : counts.getD c 0 = counts[c] := List.getD_eq_getElem _ _ hcl
  have hsum := sum_set_add counts c (counts.getD c 0 - 1) hcl
  rw [← hg] at hsum
  set ℓ := rel.headD 0 with hℓ
  have hrel : 0 < rel.length := by omega
  have hℓmem : ℓ ∈ rel := headD_mem hrel
  obtain ⟨hℓ0, hℓ2, -⟩ := h5 ℓ hℓmem
  have hp := psz_pos cs hpos c hc
  set R := reuseRat (psz cs c) K ℓ with hR
  have hR1 : ℓ + psz cs c ≤ R := reuseRat_ge' _ hp K hK ℓ
  have hR2 : R ≤ ℓ + 2 * psz cs c := reuseRat_le2 _ hp K hK ℓ
  have hps := psz_le_psum cs hpos c hc
  have hpsum := psum_nonneg cs hpos
  have hpsucc : (psucc K cs rel counts c).1 = rel.tail.orderedInsert (· ≤ ·) R := by
    simp only [psucc]; rw [insertSorted_val]; rfl
  have htail : ∀ y ∈ rel.tail, ℓ ≤ y := fun y hy =>
    le_of_pairwise_head h2 hrel y (List.mem_of_mem_tail hy)
  set rel' := rel.tail.orderedInsert (· ≤ ·) R with hrel'
  have hlen' : rel'.length = m := by
    rw [hrel', List.orderedInsert_length, List.length_tail]; omega
  have hge : ∀ y ∈ rel', ℓ ≤ y := by
    intro y hy
    rw [hrel', List.mem_orderedInsert] at hy
    rcases hy with rfl | hy
    · linarith
    · exact htail y hy
  have hhead : ℓ ≤ rel'.headD 0 := hge _ (headD_mem (by omega))
  have hS : ((S0 - (counts.set c (counts.getD c 0 - 1)).sum : ℕ) : ℚ) =
      ((S0 - counts.sum : ℕ) : ℚ) + 1 := by
    have : S0 - (counts.set c (counts.getD c 0 - 1)).sum = S0 - counts.sum + 1 := by omega
    rw [this]; push_cast; ring
  refine ⟨by rw [hpsucc]; exact hlen', by rw [hpsucc]; exact List.Pairwise.orderedInsert R _ h2.tail,
    countsOK_set cs counts h3 c _ (by omega), by simp only [psucc]; omega, ?_⟩
  rw [hpsucc]
  intro x hx
  simp only [psucc]
  rw [hS]
  have hx' := hx
  rw [hrel', List.mem_orderedInsert] at hx'
  rcases hx' with rfl | hx'
  · refine ⟨by linarith, by nlinarith, Or.inr ⟨c, hc, ℓ, hℓ0, hhead, rfl⟩⟩
  · obtain ⟨hx1, hx2, hx3⟩ := h5 x (List.mem_of_mem_tail hx')
    refine ⟨hx1, by nlinarith, ?_⟩
    rcases hx3 with h0 | ⟨c', hc', t, ht0, htl, hxe⟩
    · exact Or.inl h0
    · exact Or.inr ⟨c', hc', t, ht0, le_trans htl hhead, hxe⟩

theorem inv_reach : ∀ (fuel : ℕ) (s : List ℚ × List ℕ), Inv m cs K S0 s → s.2.sum = fuel →
    ∀ s' ∈ reachQ K cs fuel s.1 s.2, Inv m cs K S0 s' := by
  intro fuel
  induction fuel with
  | zero =>
    intro s hs _ s' hs'
    simp only [reachQ, Finset.mem_singleton] at hs'
    rw [hs']; exact hs
  | succ f ih =>
    intro s hs hsum s' hs'
    simp only [reachQ, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_range, Finset.mem_union] at hs'
    rcases hs' with rfl | ⟨c, ⟨hc, hν⟩, h | h⟩
    · exact hs
    · have hI := inv_zsucc cs K S0 hm hK hpos s.1 s.2 hs c hc hν
      apply ih _ hI _ s' h
      obtain ⟨-, -, h3, -, -⟩ := hs
      have hcl : c < s.2.length := by rw [h3.1]; exact hc
      have := sum_set_add s.2 c (s.2.getD c 0 - 1) hcl
      rw [← List.getD_eq_getElem _ 0 hcl] at this
      simp only [zsucc]; omega
    · have hI := inv_psucc cs K S0 hm hK hpos s.1 s.2 hs c hc hν
      apply ih _ hI _ s' h
      obtain ⟨-, -, h3, -, -⟩ := hs
      have hcl : c < s.2.length := by rw [h3.1]; exact hc
      have := sum_set_add s.2 c (s.2.getD c 0 - 1) hcl
      rw [← List.getD_eq_getElem _ 0 hcl] at this
      simp only [psucc]; omega

end Pres

def gq (cs : List (DPClass N)) (K : ℕ) (c : ℕ) : ℚ := psz cs c / K
def Gd (cs : List (DPClass N)) (K : ℕ) : ℕ := ∏ c ∈ Finset.range cs.length, (gq cs K c).den
def Qd (prob : Fin N → ℚ) : ℕ := ∏ j : Fin N, (prob j).den

theorem Gd_pos (cs : List (DPClass N)) (K : ℕ) : 0 < Gd cs K :=
  Finset.prod_pos (fun c _ => (gq cs K c).den_pos)

theorem Qd_pos (prob : Fin N → ℚ) : 0 < Qd prob :=
  Finset.prod_pos (fun c _ => (prob c).den_pos)

theorem gq_mul_Gd (cs : List (DPClass N)) (K : ℕ) (c : ℕ) (hc : c < cs.length) :
    ∃ z : ℤ, gq cs K c * Gd cs K = z := by
  unfold Gd
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_range.mpr hc)]
  refine ⟨(gq cs K c).num * ∏ i ∈ (Finset.range cs.length).erase c, ((gq cs K i).den : ℤ), ?_⟩
  push_cast
  rw [← mul_assoc, Rat.mul_den_eq_num]

theorem prob_mul_Qd (prob : Fin N → ℚ) (j : Fin N) : ∃ z : ℤ, prob j * Qd prob = z := by
  unfold Qd
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  refine ⟨(prob j).num * ∏ i ∈ Finset.univ.erase j, ((prob i).den : ℤ), ?_⟩
  push_cast
  rw [← mul_assoc, Rat.mul_den_eq_num]

theorem reuse_mul_Gd (cs : List (DPClass N)) (K : ℕ) (c : ℕ) (hc : c < cs.length) (t : ℚ) :
    ∃ z : ℤ, reuseRat (psz cs c) K t * Gd cs K = z := by
  obtain ⟨z, hz⟩ := gq_mul_Gd cs K c hc
  refine ⟨z * (⌈t / (psz cs c / K)⌉ + K), ?_⟩
  unfold reuseRat
  simp only [gq] at hz
  push_cast
  rw [← hz]; ring

theorem inv_mul_Gd (cs : List (DPClass N)) (K S0 : ℕ) (s : List ℚ × List ℕ)
    (hI : Inv m cs K S0 s) (x : ℚ) (hx : x ∈ s.1) : ∃ z : ℤ, x * Gd cs K = z := by
  obtain ⟨-, -, -, -, h5⟩ := hI
  rcases (h5 x hx).2.2 with rfl | ⟨c, hc, t, -, -, rfl⟩
  · exact ⟨0, by simp⟩
  · exact reuse_mul_Gd cs K c hc t

theorem size_mul_Gd (cs : List (DPClass N)) (K : ℕ) (hK : 1 ≤ K) (c : ℕ) (hc : c < cs.length) :
    ∃ z : ℤ, psz cs c * Gd cs K = z := by
  obtain ⟨z, hz⟩ := gq_mul_Gd cs K c hc
  refine ⟨K * z, ?_⟩
  simp only [gq] at hz
  have hK' : (K : ℚ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  push_cast; rw [← hz]; field_simp

theorem bestQ_cases (prob : Fin N → ℚ) (K : ℕ) (W : List ℚ → List ℕ → ℚ) (rel : List ℚ)
    (counts : List ℕ) : ∀ (l : List (DPClass N × ℕ)) (c0 : ℕ) (best : Option (Candidate N))
    (r : Candidate N), bestQ prob K W rel counts c0 l best = some r →
    best = some r ∨ ∃ i, ∃ h : i < l.length,
      candQ prob K W rel counts (c0 + i) l[i].1 l[i].2 = some r := by
  intro l
  induction l with
  | nil => intro c0 best r h; left; simpa [bestQ] using h
  | cons x rest ih =>
    intro c0 best r h
    obtain ⟨cl, ν⟩ := x
    simp only [bestQ] at h
    split at h
    · rename_i cand hcand
      rcases ih _ _ _ h with h' | ⟨i, hi, h'⟩
      · cases best with
        | none => simp at h'; subst h'; right; exact ⟨0, by simp, by simpa using hcand⟩
        | some b =>
          simp only at h'
          split_ifs at h' with hlt
          · simp at h'; subst h'; right; exact ⟨0, by simp, by simpa using hcand⟩
          · left; exact h'
      · right; refine ⟨i + 1, by simp; omega, ?_⟩
        simp only [List.getElem_cons_succ]; rw [show c0 + (i + 1) = c0 + 1 + i by omega]; exact h'
    · rcases ih _ _ _ h with h' | ⟨i, hi, h'⟩
      · left; exact h'
      · right; refine ⟨i + 1, by simp; omega, ?_⟩
        simp only [List.getElem_cons_succ]; rw [show c0 + (i + 1) = c0 + 1 + i by omega]; exact h'

theorem candQ_some (prob : Fin N → ℚ) (K : ℕ) (W : List ℚ → List ℕ → ℚ) (rel : List ℚ)
    (counts : List ℕ) (c : ℕ) (cl : DPClass N) (ν : ℕ) (r : Candidate N)
    (h : candQ prob K W rel counts c cl ν = some r) :
    ∃ ν' j, ν = ν' + 1 ∧ r.value = rel.headD 0 + prob j * cl.size +
      (1 - prob j) * W rel (counts.set c ν') +
      prob j * W (insertSorted (reuseRat cl.size K (rel.headD 0)) rel.tail).val (counts.set c ν') := by
  unfold candQ at h
  split at h
  · rename_i ν' j _
    simp only [Option.some.injEq] at h; subst h; exact ⟨ν', j, rfl, rfl⟩
  · simp at h

theorem VQ_bound (prob : Fin N → ℚ) (hp0 : ∀ j, 0 ≤ prob j) (hp1 : ∀ j, prob j ≤ 1)
    (cs : List (DPClass N)) (K S0 : ℕ) (hm : 0 < m) (hK : 1 ≤ K)
    (hpos : ∀ cl ∈ cs, 0 < cl.size) :
    ∀ (fuel : ℕ) (s : List ℚ × List ℕ), Inv m cs K S0 s → s.2.sum = fuel →
      (∃ z : ℤ, VQ prob K cs fuel s.1 s.2 * ((Gd cs K : ℚ) * (Qd prob : ℚ) ^ fuel) = z) ∧
      0 ≤ VQ prob K cs fuel s.1 s.2 ∧
      VQ prob K cs fuel s.1 s.2 ≤ fuel * ((2 * S0 + 1) * psum cs) := by
  intro fuel
  induction fuel with
  | zero => intro s _ _; simp [VQ]; exact ⟨0, by simp⟩
  | succ f ih =>
    rintro ⟨rel, counts⟩ hs hsum
    have hpsum := psum_nonneg cs hpos
    have hdefault : (∃ z : ℤ, (0 : ℚ) * ((Gd cs K : ℚ) * (Qd prob : ℚ) ^ (f + 1)) = z) ∧
        (0 : ℚ) ≤ 0 ∧ (0 : ℚ) ≤ ((f + 1 : ℕ) : ℚ) * ((2 * S0 + 1) * psum cs) :=
      ⟨⟨0, by simp⟩, le_refl _, by positivity⟩
    simp only [VQ]
    split_ifs with hall
    · exact hdefault
    · rcases hb : bestQ prob K (VQ prob K cs f) rel counts 0 (cs.zip counts) none with _ | r
      · exact hdefault
      simp only
      rcases bestQ_cases prob K (VQ prob K cs f) rel counts _ 0 none r hb with h | ⟨i, hi, h⟩
      · simp at h
      have hi1 : i < cs.length := by simp at hi; omega
      have hi2 : i < counts.length := by simp at hi; omega
      simp only [List.getElem_zip, zero_add] at h
      obtain ⟨ν', j, hν, hval⟩ := candQ_some _ _ _ _ _ _ _ _ _ h
      have hgD : counts.getD i 0 = ν' + 1 := by rw [List.getD_eq_getElem _ _ hi2, hν]
      have hzeq : zsucc rel counts i = (rel, counts.set i ν') := by
        unfold zsucc; rw [hgD]; rfl
      have hpeq : psucc K cs rel counts i =
          ((insertSorted (reuseRat cs[i].size K (rel.headD 0)) rel.tail).val, counts.set i ν') := by
        unfold psucc; rw [hgD, List.getD_eq_getElem _ _ hi1]; rfl
      have hν0 : 0 < counts.getD i 0 := by omega
      have hIz := inv_zsucc cs K S0 hm hK hpos rel counts hs i hi1 hν0
      have hIp := inv_psucc cs K S0 hm hK hpos rel counts hs i hi1 hν0
      rw [hzeq] at hIz; rw [hpeq] at hIp
      have hsum' : (counts.set i ν').sum = f := by
        have := sum_set_add counts i ν' hi2; rw [hν] at this
        simp only at hsum; omega
      obtain ⟨⟨zz, hzz⟩, hz0, hz1⟩ := ih _ hIz hsum'
      obtain ⟨⟨zp, hzp⟩, hp0', hp1'⟩ := ih _ hIp hsum'
      simp only at hzz hz0 hz1 hzp hp0' hp1'
      rw [hval]
      set ℓ := rel.headD 0
      set Wz := VQ prob K cs f rel (counts.set i ν')
      set Wp := VQ prob K cs f (insertSorted (reuseRat cs[i].size K ℓ) rel.tail).val (counts.set i ν')
      obtain ⟨h1, h2, h3, h4, h5⟩ := hs
      simp only at h1 h4 h5
      have hℓmem : ℓ ∈ rel := headD_mem (by omega)
      obtain ⟨hℓ0, hℓ2, -⟩ := h5 ℓ hℓmem
      obtain ⟨a, ha⟩ := inv_mul_Gd cs K S0 (rel, counts) ⟨h1, h2, h3, h4, h5⟩ ℓ hℓmem
      obtain ⟨b, hb'⟩ := prob_mul_Qd prob j
      obtain ⟨c', hc'⟩ := size_mul_Gd cs K hK i hi1
      rw [psz_eq cs i hi1] at hc'
      have hsz := psz_le_psum cs hpos i hi1
      rw [psz_eq cs i hi1] at hsz
      have hsz0 : 0 < cs[i].size := hpos _ (List.getElem_mem hi1)
      have hq0 := hp0 j
      have hq1 := hp1 j
      refine ⟨⟨a * (Qd prob : ℤ) ^ (f + 1) + b * c' * (Qd prob : ℤ) ^ f + ((Qd prob : ℤ) - b) * zz +
        b * zp, ?_⟩, ?_, ?_⟩
      · have e : (ℓ + prob j * cs[i].size + (1 - prob j) * Wz + prob j * Wp) *
            ((Gd cs K : ℚ) * (Qd prob : ℚ) ^ (f + 1)) =
            (ℓ * Gd cs K) * (Qd prob : ℚ) ^ (f + 1) +
            (prob j * Qd prob) * (cs[i].size * Gd cs K) * (Qd prob : ℚ) ^ f +
            ((Qd prob : ℚ) - prob j * Qd prob) * (Wz * ((Gd cs K : ℚ) * (Qd prob : ℚ) ^ f)) +
            (prob j * Qd prob) * (Wp * ((Gd cs K : ℚ) * (Qd prob : ℚ) ^ f)) := by ring
        rw [e, ha, hb', hc', hzz, hzp]; push_cast; ring
      · have : 0 ≤ prob j * cs[i].size := by positivity
        have : 0 ≤ (1 - prob j) * Wz := mul_nonneg (by linarith) hz0
        have : 0 ≤ prob j * Wp := mul_nonneg hq0 hp0'
        linarith
      · have hS : ((S0 - counts.sum : ℕ) : ℚ) ≤ S0 := by exact_mod_cast Nat.sub_le _ _
        have e1 : ℓ ≤ 2 * S0 * psum cs := by nlinarith
        have e2 : prob j * cs[i].size ≤ psum cs := by nlinarith
        have e3 : (1 - prob j) * Wz + prob j * Wp ≤ f * ((2 * S0 + 1) * psum cs) := by
          nlinarith
        push_cast
        nlinarith

def Mp (cs : List (DPClass N)) : ℕ := ∑ c ∈ Finset.range cs.length, (psz cs c).num.natAbs

theorem psum_le_Mp (cs : List (DPClass N)) : psum cs ≤ Mp cs := by
  unfold psum Mp; push_cast
  exact Finset.sum_le_sum (fun c _ => (le_abs_self _).trans (abs_le_num _))

theorem rel_bits (cs : List (DPClass N)) (K S0 : ℕ) (hpos : ∀ cl ∈ cs, 0 < cl.size)
    (s : List ℚ × List ℕ) (hI : Inv m cs K S0 s) (x : ℚ) (hx : x ∈ s.1) :
    ratBits x ≤ natBits (2 * S0 * Mp cs * Gd cs K) + natBits (Gd cs K) := by
  have hint := inv_mul_Gd cs K S0 s hI x hx
  obtain ⟨h0, h2, -⟩ := hI.2.2.2.2 x hx
  apply ratBits_le_of_mul x (Gd cs K) (2 * S0 * Mp cs) (Gd_pos _ _) hint
  rw [abs_of_nonneg h0]
  have hS : ((S0 - s.2.sum : ℕ) : ℚ) ≤ S0 := by exact_mod_cast Nat.sub_le _ _
  have h3 := psum_le_Mp cs
  have h4 := psum_nonneg cs hpos
  have h5 : (0 : ℚ) ≤ ((S0 - s.2.sum : ℕ) : ℚ) := by positivity
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
  calc x ≤ 2 * ((S0 - s.2.sum : ℕ) : ℚ) * psum cs := h2
    _ ≤ 2 * (S0 : ℚ) * Mp cs := by gcongr

theorem vq_bits (prob : Fin N → ℚ) (hp0 : ∀ j, 0 ≤ prob j) (hp1 : ∀ j, prob j ≤ 1)
    (cs : List (DPClass N)) (K S0 : ℕ) (hm : 0 < m) (hK : 1 ≤ K)
    (hpos : ∀ cl ∈ cs, 0 < cl.size) (f : ℕ) (s : List ℚ × List ℕ) (hI : Inv m cs K S0 s)
    (hf : s.2.sum = f) :
    ratBits (VQ prob K cs f s.1 s.2) ≤
      natBits (f * (2 * S0 + 1) * Mp cs) +
        2 * (natBits (Gd cs K) + f * natBits (Qd prob) + 1) := by
  obtain ⟨⟨z, hz⟩, h0, h1⟩ := VQ_bound prob hp0 hp1 cs K S0 hm hK hpos f s hI hf
  have hD : 0 < Gd cs K * Qd prob ^ f := Nat.mul_pos (Gd_pos _ _) (pow_pos (Qd_pos _) _)
  have h3 := psum_le_Mp cs
  have hb : |VQ prob K cs f s.1 s.2| ≤ ((f * (2 * S0 + 1) * Mp cs : ℕ) : ℚ) := by
    rw [abs_of_nonneg h0]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    rw [mul_assoc]
    exact h1.trans (by gcongr)
  have := ratBits_le_of_mul _ (Gd cs K * Qd prob ^ f) (f * (2 * S0 + 1) * Mp cs) hD
    ⟨z, by rw [Nat.cast_mul, Nat.cast_pow]; exact hz⟩ hb
  have a1 := natBits_mul_le (f * (2 * S0 + 1) * Mp cs) (Gd cs K * Qd prob ^ f)
  have a2 := natBits_mul_le (Gd cs K) (Qd prob ^ f)
  have a3 := natBits_pow_le (Qd prob) f
  omega

theorem natBits_Mp_le (cs : List (DPClass N)) (Bs : ℕ)
    (h : ∀ c < cs.length, ratBits (psz cs c) ≤ Bs) : natBits (Mp cs) ≤ cs.length * Bs + 1 := by
  unfold Mp
  refine (natBits_sum_le _ _).trans ?_
  have : ∑ c ∈ Finset.range cs.length, natBits (psz cs c).num.natAbs ≤
      ∑ c ∈ Finset.range cs.length, Bs :=
    Finset.sum_le_sum (fun c hc => le_trans (by unfold ratBits; omega) (h c (Finset.mem_range.mp hc)))
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at this
  omega

theorem natBits_Gd_le (cs : List (DPClass N)) (K Bs : ℕ)
    (h : ∀ c < cs.length, ratBits (psz cs c) ≤ Bs) :
    natBits (Gd cs K) ≤ cs.length * (Bs + K + 2) + 1 := by
  unfold Gd
  refine (natBits_prod_le _ _).trans ?_
  have : ∑ c ∈ Finset.range cs.length, natBits (gq cs K c).den ≤
      ∑ c ∈ Finset.range cs.length, (Bs + K + 2) := by
    apply Finset.sum_le_sum
    intro c hc
    have h1 := ratBits_div_le (psz cs c) (K : ℚ)
    have h2 := ratBits_natCast K
    have h3 := natBits_le_self K
    have h4 := h c (Finset.mem_range.mp hc)
    have h5 : natBits (gq cs K c).den ≤ ratBits (gq cs K c) := by unfold ratBits; omega
    unfold gq at h5 ⊢
    omega
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at this
  omega

theorem natBits_Qd_le (prob : Fin N → ℚ) : natBits (Qd prob) ≤ ∑ j, ratBits (prob j) + 1 := by
  unfold Qd
  refine (natBits_prod_le _ _).trans ?_
  have : ∑ j, natBits (prob j).den ≤ ∑ j, ratBits (prob j) :=
    Finset.sum_le_sum (fun j _ => by unfold ratBits; omega)
  omega

theorem ratBits_one : ratBits (1 : ℚ) = 2 := by simp [ratBits, natBits_one]

theorem natBits_N_le {N m : ℕ} (I : Instance N m) : natBits N ≤ inputLength I := by
  unfold inputLength; omega

theorem sum_bits_le {N m : ℕ} (I : Instance N m) :
    ∑ j, (ratBits (I.size j) + ratBits (I.probability j)) ≤ inputLength I := by
  unfold inputLength; omega

theorem size_bits_le {N m : ℕ} (I : Instance N m) (j : Fin N) :
    ratBits (I.size j) + ratBits (I.probability j) ≤ inputLength I :=
  le_trans (Finset.single_le_sum (f := fun j => ratBits (I.size j) + ratBits (I.probability j))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) (sum_bits_le I)

theorem probsum_le {N m : ℕ} (I : Instance N m) : ∑ j, ratBits (I.probability j) ≤ inputLength I :=
  le_trans (Finset.sum_le_sum (fun j _ => Nat.le_add_left _ (ratBits (I.size j)))) (sum_bits_le I)

theorem Pq_bits {N m : ℕ} (I : Instance N m) : ratBits (Pq I) ≤ 3 * inputLength I + 3 := by
  unfold Pq
  have h1 := ratBits_sum_le Finset.univ (fun j => I.probability j * I.size j)
  have h2 : ∑ j, ratBits (I.probability j * I.size j) ≤
      ∑ j, (ratBits (I.size j) + ratBits (I.probability j)) :=
    Finset.sum_le_sum (fun j _ => by have := ratBits_mul_le (I.probability j) (I.size j); omega)
  have h3 := sum_bits_le I
  omega

theorem eps_bits (k : ℕ) : ratBits (epsQ k) ≤ 5 * k + 4 := by
  unfold epsQ
  have h1 := ratBits_div_le 1 ((5 * k : ℕ) : ℚ)
  have h2 := ratBits_natCast (5 * k)
  have h3 := natBits_le_self (5 * k)
  rw [ratBits_one] at h1
  omega

theorem sigma_bits {N m : ℕ} (I : Instance N m) (k : ℕ) :
    ratBits (sigmaQ I k) ≤ 5 * k + 5 * inputLength I + 9 := by
  unfold sigmaQ
  have h1 := ratBits_div_le (epsQ k * Pq I) ((N : ℚ) * (N : ℚ))
  have h2 := ratBits_mul_le (epsQ k) (Pq I)
  have h3 := ratBits_mul_le (N : ℚ) (N : ℚ)
  have h4 := ratBits_natCast N
  have h5 := natBits_N_le I
  have h6 := eps_bits k
  have h7 := Pq_bits I
  omega

theorem base_bits (k : ℕ) : ratBits (baseQ k) ≤ 10 * k + 12 := by
  unfold baseQ
  have h1 := ratBits_add_le 1 (epsQ k)
  have h2 := eps_bits k
  rw [ratBits_one] at h1
  omega

theorem X_facts (N k L : ℕ) : N + 1 ≤ (N + 1) * (k + 1) * (L + 1) ∧
    k + 1 ≤ (N + 1) * (k + 1) * (L + 1) ∧ L + 1 ≤ (N + 1) * (k + 1) * (L + 1) := by
  have a : N + 1 ≤ (N + 1) * (k + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have b : (N + 1) * (k + 1) ≤ (N + 1) * (k + 1) * (L + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have c : k + 1 ≤ (N + 1) * (k + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have d : L + 1 ≤ (N + 1) * (k + 1) * (L + 1) := Nat.le_mul_of_pos_left _ (by positivity)
  omega

theorem poly1 (X : ℕ) (h : 1 ≤ X) : 5 * X * (3 * X + 10 * X + 6) * (10 * X + 12) ≤ 2090 * X ^ 3 := by
  have q1 : X ≤ X ^ 2 := by nlinarith
  have q2 : X ^ 2 ≤ X ^ 3 := by nlinarith
  ring_nf; omega

theorem class_size_bits {N m : ℕ} (I : Instance N m) (k : ℕ) (hN : 1 ≤ N) (hk : 1 ≤ k)
    (cl : DPClass N) (hcl : cl ∈ classesL I k) :
    ratBits cl.size ≤ 2200 * ((N + 1) * (k + 1) * (inputLength I + 1)) ^ 3 := by
  obtain ⟨j, hj, hsz⟩ := classes_size_mem I k cl hcl
  obtain ⟨e, he, hrs⟩ := rsz_form I k hN hk j hj
  rw [hsz, hrs]
  have a := ratBits_mul_le (sigmaQ I k) (baseQ k ^ e)
  have b := ratBits_pow_le (baseQ k) e
  have hσ := sigma_bits I k
  have hb := base_bits k
  have l1 : Nat.log 2 N ≤ N := Nat.log_le_self 2 N
  have l2 : Nat.log 2 (5 * k) ≤ 5 * k := Nat.log_le_self 2 (5 * k)
  have he' : e ≤ 5 * k * (3 * N + 10 * k + 6) := by
    refine he.trans ?_
    have : 3 * Nat.log 2 N + 2 * Nat.log 2 (5 * k) + 6 ≤ 3 * N + 10 * k + 6 := by omega
    exact Nat.mul_le_mul_left _ this
  have hc : e * ratBits (baseQ k) ≤ 5 * k * (3 * N + 10 * k + 6) * (10 * k + 12) :=
    Nat.mul_le_mul he' hb
  obtain ⟨xN, xk, xL⟩ := X_facts N k (inputLength I)
  set X := (N + 1) * (k + 1) * (inputLength I + 1)
  set L := inputLength I
  have hX1 : 1 ≤ X := by omega
  have p1 : 5 * k * (3 * N + 10 * k + 6) * (10 * k + 12) ≤ 5 * X * (3 * X + 10 * X + 6) * (10 * X + 12) := by
    gcongr <;> omega
  have p2 := poly1 X hX1
  have p3 : X ≤ X ^ 3 := Nat.le_self_pow (by norm_num) X
  omega

theorem le_sum_lengths (cs : List (DPClass N)) (h : ∀ cl ∈ cs, cl.jobs ≠ []) :
    cs.length ≤ (cs.map fun c => c.jobs.length).sum := by
  induction cs with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have h1 : a.jobs.length ≠ 0 := by
      rw [Ne, List.length_eq_zero_iff]; exact h a (by simp)
    have := ih (fun cl hcl => h cl (by simp [hcl]))
    omega

theorem mediumL_length_le {N m : ℕ} (I : Instance N m) (k : ℕ) : (mediumL I k).length ≤ N := by
  unfold mediumL restL
  exact (List.length_filter_le _ _).trans ((List.length_filter_le _ _).trans (by simp))

theorem inv_root {N m : ℕ} (I : Instance N m) (k : ℕ) :
    Inv m (classesL I k) (5 * k) (counts0 I k).sum (rel0 (m := m), counts0 I k) := by
  refine ⟨by simp [rel0], ?_, counts0_ok I k, le_refl _, ?_⟩
  · simp [rel0]
  · intro x hx
    simp only [rel0, List.mem_replicate] at hx
    obtain ⟨-, rfl⟩ := hx
    exact ⟨le_refl _, by simp, Or.inl rfl⟩

theorem reuseRat_lt' (p : ℚ) (hp : 0 < p) (K : ℕ) (hK : 1 ≤ K) (t : ℚ) :
    reuseRat p K t < t + p / K * (K + 1) := by
  have := reuseReal_lt (p : ℝ) (by exact_mod_cast hp) K hK (t : ℝ)
  rw [← reuseRat_cast] at this
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  have e : (1 + 1 / (K : ℝ)) * (p : ℝ) = ((p / K * (K + 1) : ℚ) : ℝ) := by
    push_cast; field_simp
  rw [e] at this
  have : ((reuseRat p K t : ℚ) : ℝ) < ((t + p / K * (K + 1) : ℚ) : ℝ) := by
    push_cast at this ⊢; linarith
  exact_mod_cast this

theorem gq_pos (cs : List (DPClass N)) (K : ℕ) (hK : 1 ≤ K) (hpos : ∀ cl ∈ cs, 0 < cl.size)
    (c : ℕ) (hc : c < cs.length) : 0 < gq cs K c :=
  div_pos (psz_pos cs hpos c hc) (by exact_mod_cast (by omega : 0 < K))

theorem reuse_gq (cs : List (DPClass N)) (K : ℕ) (c : ℕ) (t : ℚ) :
    reuseRat (psz cs c) K t = gq cs K c * (((⌈t / gq cs K c⌉ + K : ℤ)) : ℚ) := by
  unfold reuseRat gq; push_cast; ring

def win (cs : List (DPClass N)) (K : ℕ) (t : ℚ) : Finset ℚ :=
  (Finset.range cs.length).biUnion fun c => (Finset.range (K + 1)).image
    fun i : ℕ => gq cs K c * (((⌈t / gq cs K c⌉ : ℤ) : ℚ) + (i : ℚ))

theorem card_win (cs : List (DPClass N)) (K : ℕ) (t : ℚ) :
    (win cs K t).card ≤ cs.length * (K + 1) := by
  unfold win
  refine (Finset.card_biUnion_le).trans ?_
  calc ∑ c ∈ Finset.range cs.length, ((Finset.range (K + 1)).image
        fun i : ℕ => gq cs K c * (((⌈t / gq cs K c⌉ : ℤ) : ℚ) + (i : ℚ))).card
      ≤ ∑ c ∈ Finset.range cs.length, (K + 1) :=
        Finset.sum_le_sum (fun c _ => (Finset.card_image_le).trans (by simp))
    _ = cs.length * (K + 1) := by simp

theorem mem_win (cs : List (DPClass N)) (K S0 : ℕ) (hK : 1 ≤ K) (hpos : ∀ cl ∈ cs, 0 < cl.size)
    (hn : 0 < cs.length) (hm : 0 < m) (s : List ℚ × List ℕ) (hI : Inv m cs K S0 s) (x : ℚ)
    (hx : x ∈ s.1) : x ∈ win cs K (s.1.headD 0) := by
  obtain ⟨h1, h2, -, -, h5⟩ := hI
  have hlen : 0 < s.1.length := by omega
  have ht0 : 0 ≤ s.1.headD 0 := (h5 _ (headD_mem hlen)).1
  have htx : s.1.headD 0 ≤ x := le_of_pairwise_head h2 hlen x hx
  have hx5 := (h5 x hx).2.2
  generalize s.1.headD 0 = t at ht0 htx hx5 ⊢
  unfold win
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  rcases hx5 with rfl | ⟨c, hc, t', -, ht't, rfl⟩
  · have : t = 0 := le_antisymm htx ht0
    refine ⟨0, hn, 0, by omega, ?_⟩
    rw [this]; simp
  · have hg := gq_pos cs K hK hpos c hc
    refine ⟨c, hc, ?_⟩
    have hlt := reuseRat_lt' (psz cs c) (psz_pos cs hpos c hc) K hK t'
    rw [reuse_gq] at htx hlt ⊢
    change t' + gq cs K c * (K + 1) > _ at hlt
    generalize gq cs K c = g at hg htx hlt ⊢
    generalize ⌈t' / g⌉ + (K : ℤ) = z at htx hlt ⊢
    have hz1 : ⌈t / g⌉ ≤ z := by
      rw [Int.ceil_le, div_le_iff₀ hg]; linarith [mul_comm g (z : ℚ)]
    have hz2 : (z : ℚ) < t / g + K + 1 := by
      have : g * z < g * (t / g + K + 1) := by
        rw [mul_add, mul_add, mul_div_cancel₀ _ hg.ne']; linarith
      exact lt_of_mul_lt_mul_left this hg.le
    have hz3 : (z : ℚ) < ((⌈t / g⌉ + K + 1 : ℤ) : ℚ) := by
      push_cast; linarith [Int.le_ceil (t / g)]
    have hz4 : z < ⌈t / g⌉ + K + 1 := by exact_mod_cast hz3
    refine ⟨(z - ⌈t / g⌉).toNat, by omega, ?_⟩
    have hi : (((z - ⌈t / g⌉).toNat : ℕ) : ℤ) = z - ⌈t / g⌉ := Int.toNat_of_nonneg (by omega)
    have hi' : (((z - ⌈t / g⌉).toNat : ℕ) : ℚ) = ((z - ⌈t / g⌉ : ℤ) : ℚ) := by exact_mod_cast hi
    rw [hi']; push_cast; ring

def tset (cs : List (DPClass N)) (K Z : ℕ) : Finset ℚ :=
  insert 0 (((Finset.range cs.length) ×ˢ (Finset.range (Z + 1))).image
    fun p : ℕ × ℕ => gq cs K p.1 * (p.2 : ℚ))

theorem card_tset (cs : List (DPClass N)) (K Z : ℕ) :
    (tset cs K Z).card ≤ cs.length * (Z + 1) + 1 := by
  unfold tset
  refine (Finset.card_insert_le _ _).trans ?_
  have := Finset.card_image_le (s := (Finset.range cs.length) ×ˢ (Finset.range (Z + 1)))
    (f := fun p : ℕ × ℕ => gq cs K p.1 * (p.2 : ℚ))
  rw [Finset.card_product, Finset.card_range, Finset.card_range] at this
  omega

theorem mem_tset (cs : List (DPClass N)) (K S0 Nb R : ℕ) (σ : ℚ) (hσ : 0 < σ) (hK : 1 ≤ K)
    (hm : 0 < m) (hnN : cs.length ≤ Nb) (hS0 : S0 ≤ Nb)
    (hlo : ∀ cl ∈ cs, σ ≤ cl.size) (hhi : ∀ cl ∈ cs, cl.size ≤ R * σ)
    (s : List ℚ × List ℕ) (hI : Inv m cs K S0 s) :
    s.1.headD 0 ∈ tset cs K (2 * Nb * Nb * R * K) := by
  have hpos : ∀ cl ∈ cs, 0 < cl.size := fun cl hcl => lt_of_lt_of_le hσ (hlo cl hcl)
  obtain ⟨h1, -, -, -, h5⟩ := hI
  have hlen : 0 < s.1.length := by omega
  obtain ⟨ht0, ht2, ht3⟩ := h5 _ (headD_mem hlen)
  generalize s.1.headD 0 = t at ht0 ht2 ht3
  unfold tset
  rcases ht3 with rfl | ⟨c, hc, t', -, -, rfl⟩
  · exact Finset.mem_insert_self _ _
  apply Finset.mem_insert_of_mem
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range]
  have hg := gq_pos cs K hK hpos c hc
  rw [reuse_gq] at ht0 ht2 ⊢
  have hgσ : σ / K ≤ gq cs K c := by
    unfold gq; rw [psz_eq cs c hc]
    exact div_le_div_of_nonneg_right (hlo _ (List.getElem_mem hc)) (by positivity)
  have hps : psum cs ≤ Nb * (R * σ) := by
    unfold psum
    calc ∑ c ∈ Finset.range cs.length, psz cs c ≤ ∑ c ∈ Finset.range cs.length, R * σ :=
          Finset.sum_le_sum (fun c hc => by
            rw [psz_eq cs c (Finset.mem_range.mp hc)]
            exact hhi _ (List.getElem_mem _))
      _ = cs.length * (R * σ) := by simp
      _ ≤ Nb * (R * σ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hnN) (by positivity)
  set g := gq cs K c with hgdef
  set z : ℤ := ⌈t' / g⌉ + (K : ℤ) with hzdef
  have hz0 : (0 : ℚ) ≤ z := nonneg_of_mul_nonneg_right ht0 hg
  have hz0' : 0 ≤ z := by exact_mod_cast hz0
  have hS : ((S0 - s.2.sum : ℕ) : ℚ) ≤ Nb := by
    have : S0 - s.2.sum ≤ Nb := by omega
    exact_mod_cast this
  have hpsum0 := psum_nonneg cs hpos
  have hKq : (0 : ℚ) < K := by exact_mod_cast (by omega : 0 < K)
  have hzb : (z : ℚ) * σ ≤ ((2 * Nb * Nb * R * K : ℕ) : ℚ) * σ := by
    have e1 : (z : ℚ) * σ = K * (z * (σ / K)) := by field_simp
    have e2 : (z : ℚ) * (σ / K) ≤ g * z := by rw [mul_comm g]; exact mul_le_mul_of_nonneg_left hgσ hz0
    have e3 : g * (z : ℚ) ≤ 2 * Nb * (Nb * (R * σ)) := by
      calc g * (z : ℚ) ≤ 2 * ((S0 - s.2.sum : ℕ) : ℚ) * psum cs := ht2
        _ ≤ 2 * Nb * (Nb * (R * σ)) := by gcongr
    rw [e1]; push_cast
    calc (K : ℚ) * (z * (σ / K)) ≤ K * (2 * Nb * (Nb * (R * σ))) :=
          mul_le_mul_of_nonneg_left (by linarith) hKq.le
      _ = 2 * Nb * Nb * R * K * σ := by ring
  have hzZ : (z : ℚ) ≤ ((2 * Nb * Nb * R * K : ℕ) : ℚ) := le_of_mul_le_mul_right hzb hσ
  have hzZ' : z ≤ ((2 * Nb * Nb * R * K : ℕ) : ℤ) := by exact_mod_cast hzZ
  refine ⟨(c, z.toNat), ⟨hc, by omega⟩, ?_⟩
  have hi : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg hz0'
  have hi' : ((z.toNat : ℕ) : ℚ) = (z : ℚ) := by exact_mod_cast hi
  show g * ((z.toNat : ℕ) : ℚ) = g * (z : ℚ)
  rw [hi']

theorem fiber_card (cs : List (DPClass N)) (K S0 Nb : ℕ) (hK : 1 ≤ K) (hm : 0 < m)
    (hmN : m ≤ Nb) (hS0 : S0 ≤ Nb) (hpos : ∀ cl ∈ cs, 0 < cl.size) (hn : 0 < cs.length)
    (S : Finset (List ℚ × List ℕ)) (hS : ∀ s ∈ S, Inv m cs K S0 s) (t : ℚ) :
    (S.filter fun s => s.1.headD 0 = t).card ≤
      (Nb + 1) ^ (cs.length * (K + 1)) * (Nb + 1) ^ cs.length := by
  classical
  let A := (win cs K t).pi fun _ => Finset.range (m + 1)
  let B := Fintype.piFinset fun _ : Fin cs.length => Finset.range (Nb + 1)
  have hA : A.card ≤ (Nb + 1) ^ (cs.length * (K + 1)) := by
    simp only [A, Finset.card_pi, Finset.card_range, Finset.prod_const]
    calc (m + 1) ^ (win cs K t).card ≤ (Nb + 1) ^ (win cs K t).card :=
          Nat.pow_le_pow_left (by omega) _
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (card_win cs K t)
  have hB : B.card = (Nb + 1) ^ cs.length := by simp [B]
  have key : (S.filter fun s => s.1.headD 0 = t).card ≤ (A ×ˢ B).card := by
    apply Finset.card_le_card_of_injOn
      (fun s => ((fun a (_ : a ∈ win cs K t) => s.1.count a),
        (fun i : Fin cs.length => s.2.getD i 0)))
    · intro s hs
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hs
      obtain ⟨hsS, -⟩ := hs
      have hI := hS s hsS
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, A, B, Finset.mem_pi,
        Finset.mem_range, Fintype.mem_piFinset]
      refine ⟨fun a _ => ?_, fun i => ?_⟩
      · have := List.count_le_length (a := a) (l := s.1); rw [hI.1] at this; omega
      · have hsum : s.2.sum ≤ S0 := hI.2.2.2.1
        by_cases h : (i : ℕ) < s.2.length
        · rw [List.getD_eq_getElem _ _ h]
          have := List.le_sum_of_mem (List.getElem_mem h); omega
        · rw [List.getD_eq_default _ _ (by omega)]; omega
    · intro s hs s' hs' heq
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hs hs'
      obtain ⟨hsS, hst⟩ := hs
      obtain ⟨hsS', hst'⟩ := hs'
      have hI := hS s hsS
      have hI' := hS s' hsS'
      simp only [Prod.mk.injEq] at heq
      obtain ⟨h1, h2⟩ := heq
      have hc : ∀ a, s.1.count a = s'.1.count a := by
        intro a
        by_cases ha : a ∈ win cs K t
        · exact congrFun (congrFun h1 a) ha
        · have n1 : a ∉ s.1 := fun hm' => ha (hst ▸ mem_win cs K S0 hK hpos hn hm s hI a hm')
          have n2 : a ∉ s'.1 := fun hm' => ha (hst' ▸ mem_win cs K S0 hK hpos hn hm s' hI' a hm')
          rw [List.count_eq_zero_of_not_mem n1, List.count_eq_zero_of_not_mem n2]
      have hrel : s.1 = s'.1 :=
        List.Perm.eq_of_pairwise' hI.2.1 hI'.2.1 (List.perm_iff_count.mpr hc)
      have hl1 := hI.2.2.1.1
      have hl2 := hI'.2.2.1.1
      have hcnt : s.2 = s'.2 := by
        apply List.ext_getElem (by omega)
        intro i hi1 hi2
        have := congrFun h2 ⟨i, by omega⟩
        simp only at this
        rwa [List.getD_eq_getElem _ _ hi1, List.getD_eq_getElem _ _ hi2] at this
      exact Prod.ext hrel hcnt
  rw [Finset.card_product, hB] at key
  exact key.trans (Nat.mul_le_mul_right _ hA)

theorem card_generic (cs : List (DPClass N)) (K S0 Nb R : ℕ) (σ : ℚ) (hσ : 0 < σ) (hK : 1 ≤ K)
    (hm : 0 < m) (hmN : m ≤ Nb) (hnN : cs.length ≤ Nb) (hS0 : S0 ≤ Nb)
    (hlo : ∀ cl ∈ cs, σ ≤ cl.size) (hhi : ∀ cl ∈ cs, cl.size ≤ R * σ)
    (S : Finset (List ℚ × List ℕ)) (hS : ∀ s ∈ S, Inv m cs K S0 s) :
    S.card ≤ (cs.length * (2 * Nb * Nb * R * K + 1) + 1) *
      (Nb + 1) ^ (cs.length * (K + 1)) * (Nb + 1) ^ cs.length := by
  classical
  have hpos : ∀ cl ∈ cs, 0 < cl.size := fun cl hcl => lt_of_lt_of_le hσ (hlo cl hcl)
  rcases Nat.eq_zero_or_pos cs.length with hn | hn
  · have hsub : S ⊆ {(List.replicate m 0, [])} := by
      intro s hs
      obtain ⟨h1, -, h3, -, h5⟩ := hS s hs
      rw [Finset.mem_singleton]
      have e1 : s.1 = List.replicate m 0 := by
        rw [List.eq_replicate_iff]
        refine ⟨h1, fun b hb => ?_⟩
        rcases (h5 b hb).2.2 with h | ⟨c, hc, -⟩
        · exact h
        · omega
      have e2 : s.2 = [] := by
        rw [← List.length_eq_zero_iff, h3.1, hn]
      exact Prod.ext e1 e2
    have := Finset.card_le_card hsub
    rw [Finset.card_singleton] at this
    rw [hn]; simpa using this
  · have hmaps : Set.MapsTo (fun s : List ℚ × List ℕ => s.1.headD 0) (S : Set _)
        (tset cs K (2 * Nb * Nb * R * K) : Set ℚ) := by
      intro s hs
      exact mem_tset cs K S0 Nb R σ hσ hK hm hnN hS0 hlo hhi s (hS s hs)
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine (Finset.sum_le_card_nsmul _ _ _
      (fun t _ => fiber_card cs K S0 Nb hK hm hmN hS0 hpos hn S hS t)).trans ?_
    rw [smul_eq_mul, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (card_tset cs K _))

theorem TQ_eq_sigma {N m : ℕ} (I : Instance N m) (k : ℕ) (hN : 1 ≤ N) (hk : 1 ≤ k) :
    TQ I k = 25 * (k : ℚ) ^ 2 * (N : ℚ) ^ 3 * sigmaQ I k := by
  unfold TQ sigmaQ epsQ
  have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  push_cast
  field_simp
  ring

theorem baseQ_le_two (k : ℕ) (hk : 1 ≤ k) : baseQ k ≤ 2 := by
  unfold baseQ epsQ
  have : (1 : ℚ) ≤ ((5 * k : ℕ) : ℚ) := by exact_mod_cast (by omega : 1 ≤ 5 * k)
  have : 1 / ((5 * k : ℕ) : ℚ) ≤ 1 := by rw [div_le_one (by linarith)]; exact this
  linarith

theorem class_size_range {N m : ℕ} (I : Instance N m) (k : ℕ) (hN : 1 ≤ N) (hk : 1 ≤ k)
    (cl : DPClass N) (hcl : cl ∈ classesL I k) :
    sigmaQ I k ≤ cl.size ∧ cl.size ≤ ((50 * k ^ 2 * N ^ 3 : ℕ) : ℚ) * sigmaQ I k := by
  obtain ⟨j, hj, hsz⟩ := classes_size_mem I k cl hcl
  rw [hsz]
  have hm := (mem_mediumL I k j).mp hj
  have hge := rsz_ge I k hN hk j hj
  have hlt := rsz_lt I k hN hk j hj
  have hb := baseQ_le_two k hk
  have hT := TQ_eq_sigma I k hN hk
  have hs := I.size_pos j
  refine ⟨hm.2.trans hge, ?_⟩
  have : baseQ k * I.size j ≤ 2 * I.size j := by nlinarith
  push_cast
  rw [hT] at hm
  nlinarith [hm.1]

theorem poly2 (N k n : ℕ) (hn : n ≤ N) :
    n * (2 * N * N * (50 * k ^ 2 * N ^ 3) * (5 * k) + 1) + 1 ≤ 502 * ((N + 1) * (k + 1)) ^ 6 := by
  have a : n * (2 * N * N * (50 * k ^ 2 * N ^ 3) * (5 * k) + 1) + 1 ≤
      (N + 1) * (500 * ((N + 1) ^ 5 * (k + 1) ^ 3) + 1) + 1 := by
    have : 2 * N * N * (50 * k ^ 2 * N ^ 3) * (5 * k) = 500 * (N ^ 5 * k ^ 3) := by ring
    rw [this]
    gcongr <;> omega
  have b : (k + 1) ^ 3 ≤ (k + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have d : (N + 1) * (500 * ((N + 1) ^ 5 * (k + 1) ^ 3) + 1) + 1 ≤
      500 * ((N + 1) ^ 6 * (k + 1) ^ 6) + (N + 1) + 1 := by
    have : (N + 1) * ((N + 1) ^ 5 * (k + 1) ^ 3) ≤ (N + 1) ^ 6 * (k + 1) ^ 6 := by
      calc (N + 1) * ((N + 1) ^ 5 * (k + 1) ^ 3) = (N + 1) ^ 6 * (k + 1) ^ 3 := by ring
        _ ≤ (N + 1) ^ 6 * (k + 1) ^ 6 := Nat.mul_le_mul_left _ b
    nlinarith
  have e : N + 1 ≤ (N + 1) ^ 6 * (k + 1) ^ 6 := by
    calc N + 1 ≤ (N + 1) ^ 6 := Nat.le_self_pow (by norm_num) _
      _ ≤ (N + 1) ^ 6 * (k + 1) ^ 6 := Nat.le_mul_of_pos_right _ (by positivity)
  rw [mul_pow]
  omega

theorem pow_succ_le_pow_add (N d : ℕ) : (N + 1) ^ d ≤ (N + d) ^ d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · exact Nat.pow_le_pow_left (by omega) _

end J

theorem RS_bits : ∃ C e : ℕ, ∀ {N m : ℕ} (I : Instance N m) (k : ℕ), 0 < m → m < N → 1 ≤ k →
    GlobalBits I.probability (5 * k) (classesL I k)
      (C * ((N + 1) * (k + 1) * (inputLength I + 1)) ^ e) ∧
    ∀ s ∈ RS I k, StateBits I.probability (5 * k) (classesL I k)
      (C * ((N + 1) * (k + 1) * (inputLength I + 1)) ^ e) s := by
  refine ⟨10000, 4, ?_⟩
  intro N m I k hm hmN hk
  have hN : 1 ≤ N := by omega
  obtain ⟨xN, xk, xL⟩ := J.X_facts N k (inputLength I)
  have hBs : ∀ c < (classesL I k).length, ratBits (J.psz (classesL I k) c) ≤
      2200 * ((N + 1) * (k + 1) * (inputLength I + 1)) ^ 3 := by
    intro c hc; rw [J.psz_eq _ c hc]; exact J.class_size_bits I k hN hk _ (List.getElem_mem hc)
  have hpos : ∀ cl ∈ classesL I k, 0 < cl.size := by
    intro cl hcl
    obtain ⟨j, hj, hsz⟩ := classes_size_mem I k cl hcl
    rw [hsz]; exact lt_of_lt_of_le (I.size_pos j) (rsz_ge I k hN hk j hj)
  have hok := classes_ok I k hN hk
  have hcnt : counts0 I k = (classesL I k).map fun c => c.jobs.length := rfl
  have hS0N : (counts0 I k).sum ≤ N := by rw [counts0_sum]; exact J.mediumL_length_le I k
  have hnS : (classesL I k).length ≤ (counts0 I k).sum := by
    rw [hcnt]; exact J.le_sum_lengths _ hok.nonempty
  have hroot := J.inv_root I k
  have hM := J.natBits_Mp_le (classesL I k) _ hBs
  have hG := J.natBits_Gd_le (classesL I k) (5 * k) _ hBs
  have hQ := J.natBits_Qd_le I.probability
  have hQL := J.probsum_le I
  have hp0 : ∀ j, 0 ≤ I.probability j := fun j => (I.probability_pos j).le
  set L := inputLength I with hL
  set X := (N + 1) * (k + 1) * (L + 1) with hX
  set cs := classesL I k with hcs
  set S0 := (counts0 I k).sum with hS0
  have hX1 : 1 ≤ X := by omega
  have hX4 : X ≤ X ^ 4 := Nat.le_self_pow (by norm_num) X
  have hXX : X * X ≤ X ^ 4 := by
    calc X * X = X ^ 2 := by ring
      _ ≤ X ^ 4 := Nat.pow_le_pow_right hX1 (by norm_num)
  have hX34 : X ^ 3 ≤ X ^ 4 := Nat.pow_le_pow_right hX1 (by norm_num)
  have e1 : cs.length * (2200 * X ^ 3) ≤ 2200 * X ^ 4 := by
    calc cs.length * (2200 * X ^ 3) ≤ X * (2200 * X ^ 3) := Nat.mul_le_mul_right _ (by omega)
      _ = 2200 * X ^ 4 := by ring
  have e2 : cs.length * (2200 * X ^ 3 + 5 * k + 2) ≤ 2200 * X ^ 4 + 5 * (X * X) + 2 * X := by
    calc cs.length * (2200 * X ^ 3 + 5 * k + 2) ≤ X * (2200 * X ^ 3 + 5 * X + 2) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = 2200 * X ^ 4 + 5 * (X * X) + 2 * X := by ring
  have hB : ∀ y : ℕ, y ≤ 9000 * X ^ 4 → y ≤ 10000 * X ^ 4 := fun y hy => by omega
  refine ⟨⟨by omega, by omega, ?_⟩, ?_⟩
  · intro cl hcl
    have hlen : cl.jobs.length ≤ S0 := by
      rw [hS0, hcnt]; exact List.le_sum_of_mem (List.mem_map_of_mem hcl)
    have h3 := J.class_size_bits I k hN hk cl hcl
    rw [← hL, ← hX] at h3
    refine ⟨by omega, by omega, fun j _ => ?_⟩
    have h4 := J.size_bits_le I j
    rw [← hL] at h4
    have := j.isLt
    exact ⟨by omega, by omega⟩
  · intro s hs
    have hI : J.Inv m cs (5 * k) S0 s :=
      J.inv_reach cs (5 * k) S0 hm (by omega) hpos S0 _ hroot rfl s hs
    have hsum : s.2.sum ≤ S0 := hI.2.2.2.1
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      have h1 := J.rel_bits cs (5 * k) S0 hpos s hI x hx
      have a1 := natBits_mul_le (2 * S0 * J.Mp cs) (J.Gd cs (5 * k))
      have a2 := natBits_mul_le (2 * S0) (J.Mp cs)
      have a3 := natBits_mul_le 2 S0
      have a4 := natBits_le_self 2
      have a5 := natBits_le_self S0
      omega
    · rw [hI.1]; omega
    · intro c hc
      have := List.le_sum_of_mem hc
      omega
    · rw [hI.2.2.1.1]; omega
    · have h1 := J.vq_bits I.probability hp0 I.probability_le_one cs (5 * k) S0 hm (by omega) hpos
        s.2.sum s hI rfl
      have e3 : s.2.sum * natBits (J.Qd I.probability) ≤ X * X :=
        Nat.mul_le_mul (by omega) (by omega)
      have a1 := natBits_mul_le (s.2.sum * (2 * S0 + 1)) (J.Mp cs)
      have a2 := natBits_mul_le s.2.sum (2 * S0 + 1)
      have a4 := natBits_le_self s.2.sum
      have a5 := natBits_le_self (2 * S0 + 1)
      omega

theorem RS_card : ∃ C e : ℕ, ∀ {N m : ℕ} (I : Instance N m) (k : ℕ), 0 < m → m < N → 1 ≤ k →
    (RS I k).card ≤ C * ((N + 1) * (k + 1)) ^ e *
      (N + (classesL I k).length * (5 * k + 1)) ^ ((classesL I k).length * (5 * k + 1)) *
      (N + 1) ^ (classesL I k).length := by
  refine ⟨502, 6, ?_⟩
  intro N m I k hm hmN hk
  have hN : 1 ≤ N := by omega
  have hok := classes_ok I k hN hk
  have hcnt : counts0 I k = (classesL I k).map fun c => c.jobs.length := rfl
  have hS0N : (counts0 I k).sum ≤ N := by rw [counts0_sum]; exact J.mediumL_length_le I k
  have hnS : (classesL I k).length ≤ (counts0 I k).sum := by
    rw [hcnt]; exact J.le_sum_lengths _ hok.nonempty
  have hpos : ∀ cl ∈ classesL I k, 0 < cl.size := fun cl hcl =>
    lt_of_lt_of_le (sigmaQ_pos I k hN hk) (J.class_size_range I k hN hk cl hcl).1
  have hS : ∀ s ∈ RS I k, J.Inv m (classesL I k) (5 * k) (counts0 I k).sum s := fun s hs =>
    J.inv_reach (classesL I k) (5 * k) (counts0 I k).sum hm (by omega) hpos _ _ (J.inv_root I k)
      rfl s hs
  have hb := J.card_generic (classesL I k) (5 * k) (counts0 I k).sum N (50 * k ^ 2 * N ^ 3)
    (sigmaQ I k) (sigmaQ_pos I k hN hk) (by omega) hm hmN.le (by omega) hS0N
    (fun cl hcl => (J.class_size_range I k hN hk cl hcl).1)
    (fun cl hcl => (J.class_size_range I k hN hk cl hcl).2) (RS I k) hS
  have h1 := J.poly2 N k (classesL I k).length (by omega)
  have h2 := J.pow_succ_le_pow_add N ((classesL I k).length * (5 * k + 1))
  refine hb.trans ?_
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h2)

theorem classes_length_le : ∃ C : ℕ, ∀ {N m : ℕ} (I : Instance N m) (k : ℕ), 1 ≤ N → 1 ≤ k →
    (classesL I k).length ≤ C * k * (Nat.log 2 N + Nat.log 2 k + 1) := by
  refine ⟨61, ?_⟩
  intro N m I k hN hk
  set E := 5 * k * (3 * Nat.log 2 N + 2 * Nat.log 2 (5 * k) + 6) with hE
  have hsub : ((classesL I k).map DPClass.size).toFinset ⊆
      (Finset.range (E + 1)).image (fun e => sigmaQ I k * baseQ k ^ e) := by
    intro x hx
    simp only [List.mem_toFinset, List.mem_map] at hx
    obtain ⟨cl, hcl, rfl⟩ := hx
    obtain ⟨j, hj, hsz⟩ := classes_size_mem I k cl hcl
    obtain ⟨e, he, hrs⟩ := rsz_form I k hN hk j hj
    simp only [Finset.mem_image, Finset.mem_range]
    exact ⟨e, by omega, by rw [hsz, hrs]⟩
  have hnd := (classes_ok I k hN hk).sizes_nodup
  have h1 : (classesL I k).length = ((classesL I k).map DPClass.size).toFinset.card := by
    rw [List.toFinset_card_of_nodup hnd, List.length_map]
  have h2 := Finset.card_le_card hsub
  have h3 := Finset.card_image_le (s := Finset.range (E + 1))
    (f := fun e => sigmaQ I k * baseQ k ^ e)
  rw [Finset.card_range] at h3
  have h4 := J.log_five_mul_le k hk
  have h5 : E + 1 ≤ 61 * k * (Nat.log 2 N + Nat.log 2 k + 1) := by
    rw [hE]
    have : 5 * k * (3 * Nat.log 2 N + 2 * Nat.log 2 (5 * k) + 6) ≤
        5 * k * (3 * Nat.log 2 N + 2 * (Nat.log 2 k + 3) + 6) := by gcongr
    nlinarith
  omega

end QP
end BernoulliQPTAS.Scheduling

end


