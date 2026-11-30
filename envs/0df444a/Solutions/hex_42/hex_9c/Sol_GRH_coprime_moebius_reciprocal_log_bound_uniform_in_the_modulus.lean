-- Prove2me | solution 1 for GRH.coprime_moebius_reciprocal_log_bound_uniform_in_the_modulus
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T07:21:34.237108+00:00
-- url     : https://prove2.me/submissions/6cdb340e-9f55-4f5e-890a-e437412467bf

import Theorems.hex_f5.hex_98.Thm_GRH_coprime_moebius_reciprocal_sums_decay_logarithmically
import Theorems.hex_ad.hex_e3.Thm_Helfgott_coprime_mobius_reciprocal_le_one
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset GRH.LogarithmicMoebius
open scoped Classical

/- The finite prime-removal recursion is adapted from the checked fixed-modulus bound.
https://prove2.me/submissions/b73a3363-e64e-4682-b876-64d7495c96e8 -/
private noncomputable def harm (q U : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 U, if n.Coprime q then (ArithmeticFunction.moebius n : ℝ)/n else 0
private theorem harmBound (q U : ℕ) : |harm q U| ≤ 1 := Helfgott.coprime_mobius_reciprocal_le_one q U
private theorem scalePos (N : ℕ) : 0 < scale N := by
  unfold scale
  linarith [Real.log_nonneg (by simp : (1:ℝ) ≤ (N:ℝ)+1)]

private theorem sumMultiples {R : Type*} [AddCommMonoid R] (p N : ℕ) (hp : 0 < p) (f : ℕ → R) :
    (∑ k ∈ (range (N+1)).filter (fun k => p ∣ k), f k) =
      ∑ k ∈ range (N/p+1), f (p*k) := by
  refine sum_nbij' (i:=fun k => k/p) (j:=fun k => p*k) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hk).1))))
  · intro k hk
    have h := (Nat.le_div_iff_mul_le hp).mp (Nat.lt_succ_iff.mp (mem_range.mp hk))
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (by simpa only [mul_comm] using h)),
      dvd_mul_right ..⟩
  · intro k hk
    exact Nat.mul_div_cancel' (mem_filter.mp hk).2
  · intro k _
    exact Nat.mul_div_cancel_left k hp
  · intro k hk
    rw [Nat.mul_div_cancel' (mem_filter.mp hk).2]

private theorem primeMu (p n : ℕ) (hp : p.Prime) :
    ArithmeticFunction.moebius (p*n) = if p ∣ n then 0 else -ArithmeticFunction.moebius n := by
  by_cases h : p ∣ n
  · rw [if_pos h]
    apply ArithmeticFunction.moebius_eq_zero_of_not_squarefree
    intro hs
    exact (Nat.squarefree_iff_prime_squarefree.mp hs p hp) (Nat.mul_dvd_mul_left p h)
  · rw [if_neg h, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
        (hp.coprime_iff_not_dvd.mpr h), ArithmeticFunction.moebius_apply_prime hp,neg_one_mul]

private theorem primeStep (p q U : ℕ) (hp : p.Prime) :
    |harm (p*q) U| ≤ |harm q U|+|harm (p*q) (U/p)|/(p:ℝ) := by
  classical
  by_cases hq : p ∣ q
  · have eq (n : ℕ) : n.Coprime (p*q) ↔ n.Coprime q :=
      ⟨fun h => (Nat.coprime_mul_iff_right.mp h).2,fun h => Nat.coprime_mul_iff_right.mpr
        ⟨h.coprime_dvd_right hq,h⟩⟩
    have e : harm (p*q) U = harm q U := by simp only [harm,eq]
    rw [e]
    exact le_add_of_nonneg_right (by positivity)
  let f := fun n : ℕ => (ArithmeticFunction.moebius n : ℝ)/n
  let g := fun n : ℕ => if n.Coprime q then f n else 0
  have pref (d V : ℕ) : harm d V = ∑ n ∈ range (V+1), if n.Coprime d then f n else 0 := by
    have hi : range (V+1)=insert 0 (Icc 1 V) := by ext n;simp;omega
    rw [hi,sum_insert (by simp)]
    simp [f,harm]
  have eqp (k : ℕ) : k.Coprime p ↔ ¬p ∣ k := Nat.coprime_comm.trans hp.coprime_iff_not_dvd
  have skip (k : ℕ) : (if ¬p ∣ k then g k else 0) = if k.Coprime (p*q) then f k else 0 := by
    simp only [Nat.coprime_mul_iff_right,eqp]
    by_cases hd : p ∣ k <;> simp [g,hd]
  have ev (k : ℕ) : g (p*k) = -(if k.Coprime (p*q) then f k else 0)/(p:ℝ) := by
    have hc : p.Coprime q := hp.coprime_iff_not_dvd.mpr hq
    dsimp only [g,f]
    rw [primeMu p k hp]
    by_cases hk : k.Coprime q
    · have left := Nat.coprime_mul_iff_left.mpr ⟨hc,hk⟩
      rw [if_pos left]
      by_cases hd : p ∣ k
      · have right : ¬k.Coprime (p*q) := fun h => (eqp k).mp (Nat.coprime_mul_iff_right.mp h).1 hd
        simp only [if_pos hd,if_neg right,Int.cast_zero,zero_div,neg_zero]
      · have right := Nat.coprime_mul_iff_right.mpr ⟨(eqp k).mpr hd,hk⟩
        rw [if_pos right,if_neg hd,Int.cast_neg,Nat.cast_mul]
        ring
    · have left : ¬(p*k).Coprime q := fun h => hk (Nat.coprime_mul_iff_left.mp h).2
      have right : ¬k.Coprime (p*q) := fun h => hk (Nat.coprime_mul_iff_right.mp h).2
      simp only [if_neg left,if_neg right,neg_zero,zero_div]
  have sum := sum_filter_add_sum_filter_not (range (U+1)) (fun n => p ∣ n) g
  rw [sumMultiples p U hp.pos] at sum
  simp_rw [ev] at sum
  rw [← sum_div,sum_neg_distrib,sum_filter] at sum
  simp_rw [skip] at sum
  rw [← pref (p*q) (U/p),← pref (p*q) U] at sum
  change _=∑ n ∈ range (U+1), if n.Coprime q then f n else 0 at sum
  rw [← pref q U] at sum
  rw [neg_div] at sum
  have recurrence : harm (p*q) U=harm q U+harm (p*q) (U/p)/(p:ℝ) := by linarith only [sum]
  rw [recurrence]
  simpa only [abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) p)] using
    abs_add_le (harm q U) (harm (p*q) (U/p)/(p:ℝ))

private theorem harmEq (q U : ℕ) [NeZero q] : GRH.reducedMoebiusHarmonic q U = harm q U := by
  unfold GRH.reducedMoebiusHarmonic harm
  rw [show Icc 1 U = Ioc 0 U by ext k; simp; omega]
  simp only [ZMod.isUnit_iff_coprime]

private noncomputable def parityFactor (q : ℕ) : ℝ := if 2 ∣ q then 2 else 1

private theorem parityBounds (q : ℕ) : 1 ≤ parityFactor q ∧ parityFactor q ≤ 2 := by
  unfold parityFactor
  split <;> norm_num

private theorem parityMono (p q : ℕ) : parityFactor q ≤ parityFactor (p*q) := by
  by_cases h : 2 ∣ q
  · simp [parityFactor,h,dvd_mul_of_dvd_right h p]
  · simpa only [parityFactor,if_neg h] using (parityBounds (p*q)).1

private theorem modulusStep (K : ℝ) (hK : 9 ≤ K) (p q : ℕ) (hp : p.Prime) (hq : 0<q) (h : ¬p ∣ q) :
    K*parityFactor q*Real.sqrt q +
      (K*parityFactor (p*q)*Real.sqrt (p*q:ℕ) + Real.log p)/(p:ℝ) ≤
      K*parityFactor (p*q)*Real.sqrt (p*q:ℕ) := by
  have hk : 0≤K := by linarith
  have hpp : 0<(p:ℝ) := by exact_mod_cast hp.pos
  have hqq : (1:ℝ)≤q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hq.ne'
  have sq : 1 ≤ Real.sqrt (q:ℝ) := by simpa using Real.sqrt_le_sqrt hqq
  have wf := (parityBounds q).1
  have gain : (10/9:ℝ)*(p:ℝ)*parityFactor q ≤ ((p:ℝ)-1)*Real.sqrt p*parityFactor (p*q) := by
    by_cases two : p=2
    · subst p
      have low : (4/3:ℝ) ≤ Real.sqrt 2 := by nlinarith [Real.sq_sqrt (by norm_num : 0≤(2:ℝ)),Real.sqrt_nonneg (2:ℝ)]
      simp only [parityFactor,h,if_false,dvd_mul_right,if_true,Nat.cast_ofNat]
      linarith only [low]
    · have p3 : (3:ℝ)≤p := by exact_mod_cast (by have := hp.two_le; omega : 3≤p)
      have rt : (5/3:ℝ)≤Real.sqrt p := by
        nlinarith only [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) p),Real.sqrt_nonneg (p:ℝ),p3]
      have lower := mul_le_mul (show (2/3:ℝ)*p ≤ (p:ℝ)-1 by linarith) rt (by norm_num) (by linarith : 0≤(p:ℝ)-1)
      have mg := mul_le_mul lower (parityMono p q) (by linarith only [wf]) (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
      linarith only [mg]
  have big : 9 ≤ K*parityFactor q*Real.sqrt q := by
    calc (9:ℝ) ≤ K := hK
         _ ≤ K*parityFactor q := le_mul_of_one_le_right hk wf
         _ ≤ _ := le_mul_of_one_le_right (mul_nonneg hk (zero_le_one.trans wf)) sq
  have gap := mul_le_mul_of_nonneg_right gain (mul_nonneg hk (Real.sqrt_nonneg (q:ℝ)))
  have gain' := mul_le_mul_of_nonneg_right big (show 0≤(p:ℝ)/9 by positivity)
  have lp := Real.log_le_sub_one_of_pos hpp
  rw [Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg (α:=ℝ) p)]
  have e : (K*parityFactor (p*q)*(Real.sqrt p*Real.sqrt q)+Real.log p)/p ≤
      K*parityFactor (p*q)*(Real.sqrt p*Real.sqrt q) - K*parityFactor q*Real.sqrt q :=
    (div_le_iff₀ hpp).mpr (by nlinarith only [gap,gain',lp])
  linarith only [e]

private theorem allQ (K : ℝ) (hK : 9 ≤ K) (base : ∀ U : ℕ, |harm 1 U| *scale U ≤ K)
    (q : ℕ) (hq : 0<q) : ∀ U : ℕ, |harm q U| * scale U ≤ K*parityFactor q*Real.sqrt q := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases h1 : q=1
    · subst q
      simpa [parityFactor] using base
    obtain ⟨p,hp,d,rfl⟩ := Nat.exists_prime_and_dvd h1
    have hd : 0<d := Nat.pos_of_ne_zero (by rintro rfl; simp at hq)
    have lt : d<p*d := by simpa only [one_mul] using (Nat.mul_lt_mul_right hd).mpr hp.one_lt
    have hb := ih d lt hd
    have hk : 0≤K := by linarith
    by_cases divides : p ∣ d
    · have he (n : ℕ) : n.Coprime (p*d) ↔ n.Coprime d :=
        ⟨fun h => (Nat.coprime_mul_iff_right.mp h).2,fun h => Nat.coprime_mul_iff_right.mpr ⟨h.coprime_dvd_right divides,h⟩⟩
      intro U
      have eq : harm (p*d) U = harm d U := by simp only [harm,he]
      rw [eq]
      exact (hb U).trans (mul_le_mul (mul_le_mul_of_nonneg_left (parityMono p d) hk)
        (Real.sqrt_le_sqrt (by exact_mod_cast lt.le)) (Real.sqrt_nonneg _)
        (mul_nonneg hk (zero_le_one.trans (parityBounds _).1)))
    · intro U
      induction U using Nat.strong_induction_on with
      | h U ihU =>
        by_cases zero : U=0
        · subst U
          simp only [harm,Icc_eq_empty_of_lt (by decide : 0<1),sum_empty,abs_zero,zero_mul]
          exact mul_nonneg (mul_nonneg hk (zero_le_one.trans (parityBounds _).1)) (Real.sqrt_nonneg _)
        have small := ihU (U/p) (Nat.div_lt_self (Nat.pos_of_ne_zero zero) hp.one_lt)
        have lp : 0≤Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
        have hU : scale U ≤ scale (U/p)+Real.log p := by
          have hh := (Nat.div_lt_iff_lt_mul hp.pos).mp (Nat.lt_succ_self (U/p))
          have e : (U:ℝ)+1 ≤ (((U/p : ℕ):ℝ)+1)*(p:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hh
          have hl := Real.log_le_log (by positivity) e
          rw [Real.log_mul (by positivity) (by exact_mod_cast hp.ne_zero)] at hl
          unfold scale
          linarith
        have su : |harm (p*d) (U/p)| * scale U ≤ K*parityFactor (p*d)*Real.sqrt (p*d:ℕ)+Real.log p := by
          calc
            _ ≤ |harm (p*d) (U/p)| * (scale (U/p)+Real.log p) := mul_le_mul_of_nonneg_left hU (abs_nonneg _)
            _ ≤ _ := by rw [mul_add]; exact add_le_add small ((mul_le_mul_of_nonneg_right (harmBound _ _) lp).trans_eq (one_mul _))
        have st := mul_le_mul_of_nonneg_right (primeStep p d U hp) (scalePos U).le
        apply st.trans
        rw [add_mul,div_mul_eq_mul_div]
        exact (add_le_add (hb U) (div_le_div_of_nonneg_right su (Nat.cast_nonneg _))).trans
          (modulusStep K hK p d hp hd divides)

theorem solution : ∃ K : ℝ, 0≤K ∧ ∀ (q : ℕ) [NeZero q] (U : ℕ),
    |GRH.reducedMoebiusHarmonic q U| * scale U ≤ K*Real.sqrt q := by
  obtain ⟨C,hC,h⟩ := GRH.coprime_moebius_reciprocal_sums_decay_logarithmically 1
  let K := C+9
  have hK : 9 ≤ K := by dsimp [K]; linarith
  have hk : 0 ≤ K := by linarith
  have hb (U : ℕ) : |harm 1 U| *scale U ≤ K := by
    have e : |harm 1 U| *scale U ≤ C := by simpa only [harmEq] using h U
    exact e.trans (by dsimp [K];linarith)
  refine ⟨2*K,by positivity,fun q _ U => ?_⟩
  rw [harmEq]
  exact (allQ K hK hb q (NeZero.pos q) U).trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (parityBounds q).2 hk).trans_eq (mul_comm K 2)) (Real.sqrt_nonneg _))
