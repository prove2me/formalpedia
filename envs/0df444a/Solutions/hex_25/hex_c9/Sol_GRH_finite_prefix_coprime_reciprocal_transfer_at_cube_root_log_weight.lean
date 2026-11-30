-- Prove2me | solution 1 for GRH.finite_prefix_coprime_reciprocal_transfer_at_cube_root_log_weight
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T09:31:23.225505+00:00
-- url     : https://prove2.me/submissions/f517dd36-11fe-4506-9e12-8f0681ec1b5c

import Theorems.hex_4f.hex_1d.Thm_GRH_cube_root_log_cutoff_for_moebius_prime_progression_errors
import Theorems.hex_ad.hex_e3.Thm_Helfgott_coprime_mobius_reciprocal_le_one
import Theorems.hex_28.hex_f8.Thm_Helfgott_moebius_reciprocal_el_marraki_bound
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter Topology GRH.LogarithmicMoebius MeasureTheory
open GRH.LogMoments GRH.ExponentialMoebius
open scoped Classical Interval

private noncomputable def harm (q U : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 U, if n.Coprime q then (ArithmeticFunction.moebius n : ℝ)/n else 0
private noncomputable def mert (U : ℕ) : ℝ := ∑ n ∈ Icc 1 U, (ArithmeticFunction.moebius n : ℝ)

private theorem sc1 (n : ℕ) : 1 ≤ scale n := by
  unfold scale
  linarith [Real.log_nonneg (by simp : (1:ℝ) ≤ (n:ℝ)+1)]
private theorem r1 (n : ℕ) : 1 ≤ rootLog n :=
  Real.one_le_rpow (sc1 n) (by norm_num)
private theorem r0 (n : ℕ) : 0 < rootLog n := zero_lt_one.trans_le (r1 n)
private theorem rcube (n : ℕ) : rootLog n ^ 3 = scale n := by
  unfold rootLog
  rw [← Real.rpow_natCast,← Real.rpow_mul (zero_le_one.trans (sc1 n))]
  norm_num
private theorem rm {m n : ℕ} (h : m≤n) : rootLog m ≤ rootLog n := by
  apply Real.rpow_le_rpow (zero_le_one.trans (sc1 _)) _ (by norm_num)
  exact add_le_add_right (Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)) 1
private theorem wp (c : ℝ) (n : ℕ) : 0<damping c n := Real.exp_pos _
private theorem wm {c : ℝ} (hc : 0≤c) {m n : ℕ} (h : m≤n) : damping c m ≤ damping c n :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (rm h) hc)
private theorem logDiv (n d : ℕ) (hd : 0<d) : scale n ≤ scale (n/d)+Real.log (d:ℝ) := by
  have hh := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (n/d))
  have e : (n:ℝ)+1 ≤ (((n/d : ℕ):ℝ)+1)*(d:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hh
  have hl := Real.log_le_log (by positivity) e
  rw [Real.log_mul (by positivity) (by exact_mod_cast hd.ne')] at hl
  unfold scale
  linarith
private theorem rootDiff (n d : ℕ) (dp : 0<d) :
    (rootLog n-rootLog (n/d))*(rootLog n)^2 ≤ Real.log (d:ℝ) := by
  let u := rootLog n
  let v := rootLog (n/d)
  have vu : v≤u := rm (Nat.div_le_self n d)
  have z := mul_nonneg (sub_nonneg.mpr vu) (add_nonneg (mul_nonneg (r0 n).le (r0 (n/d)).le) (sq_nonneg v))
  change (u-v)*u^2 ≤ _
  have cube : u^3 ≤ v^3+Real.log (d:ℝ) := by dsimp only [u,v];rw [rcube,rcube];exact logDiv n d dp
  change 0≤(u-v)*(u*v+v^2) at z
  nlinarith only [z,cube]
private theorem wshift {c : ℝ} (_hc : 0≤c) (small : c≤1/2) (n d : ℕ) (dp : 0<d) :
    damping c n ≤ Real.sqrt d * damping c (n/d) := by
  have d0 : (0:ℝ)<d := by exact_mod_cast dp
  have u1 : 1 ≤ (rootLog n)^2 := one_le_pow₀ (r1 n)
  have dr := sub_nonneg.mpr (rm (Nat.div_le_self n d))
  have dd := (le_mul_of_one_le_right dr u1).trans (rootDiff n d dp)
  have ex : 2*(c*(rootLog n-rootLog (n/d))) ≤ Real.log (d:ℝ) := by
    nlinarith only [dd,mul_nonneg dr (sub_nonneg.mpr small)]
  have le := Real.exp_le_exp.mpr ex
  rw [two_mul,Real.exp_add,Real.exp_log d0] at le
  have s : Real.exp (c*(rootLog n-rootLog (n/d))) ≤ Real.sqrt d := by
    nlinarith only [le,Real.sq_sqrt d0.le,Real.sqrt_nonneg (d:ℝ),Real.exp_pos (c*(rootLog n-rootLog (n/d)))]
  rw [mul_sub,Real.exp_sub] at s
  exact (div_le_iff₀ (wp c (n/d))).mp s

private theorem base (c C : ℝ) (cp : 0<c) (cs : c≤1/2) (hC : 0≤C) (X : ℕ)
    (saved : ∀ j : ℕ, j≤X → |residue ((1:(ZMod 1)ˣ):ZMod 1) j| * damping c j ≤ C*j)
    (N : ℕ) (nx : N≤X) : |harm 1 N| * damping c N ≤ (Real.exp 8+Real.exp 1+8)*(C+1) := by
  have hs (j : ℕ) (jx : j≤X) : |mert j| * damping c j ≤ C*j := by
    have e : residue ((1:(ZMod 1)ˣ):ZMod 1) j = mert j := by
      unfold residue mert
      rw [show Icc 1 j = Ioc 0 j by ext k; simp; omega]
      apply sum_congr rfl
      intro k _
      exact if_pos (Subsingleton.elim ..)
    simpa only [e] using saved j jx
  have ht (n : ℕ) : |mert n| ≤ (n:ℝ) := by
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _k ∈ Icc 1 n, (1:ℝ) := sum_le_sum (fun k _ => by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=k)))
      _ = _ := by simp
  let f := fun t : ℝ => |mert ⌊t⌋₊|/t
  have measurable_f : Measurable f :=
    (continuous_abs.measurable.comp ((measurable_of_countable mert).comp Nat.measurable_floor)).div measurable_id
  have fsmall (t : ℝ) (ht1 : 1 ≤ t) : f t ≤ 1 := (div_le_one₀ (by linarith)).mpr
    ((ht _).trans (Nat.floor_le (by linarith)))
  have hInt (a b : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) : IntervalIntegrable f volume a b := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    apply IntegrableOn.of_bound measure_Ioc_lt_top measurable_f.aestronglyMeasurable 1
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht'
    have h := ha.trans ht'.1.le
    have hpos : 0 ≤ f t := div_nonneg (abs_nonneg _) (by linarith)
    simpa only [Real.norm_eq_abs,abs_of_nonneg hpos] using fsmall t h
  by_cases big : 8≤rootLog N
  · let Y := splitPoint N
    let D := N/Y
    let x : ℝ := N
    let r := x/Y
    have g := GRH.cube_root_log_cutoff_for_moebius_prime_progression_errors.1 c cp cs N big
    have yp : 0<Y := by have := g.two_le;change 2≤Y at this;omega
    have yn : Y≤N := (Nat.le_mul_of_pos_right Y yp).trans g.square_le
    have np := yp.trans_le yn
    have hx : 1≤x := by dsimp [x];exact_mod_cast np
    have xp : 0<x := by dsimp [x];exact_mod_cast np
    have y0 : (0:ℝ)<Y := by exact_mod_cast yp
    have r1' : 1≤r := (one_le_div y0).mpr (by dsimp only [x];exact_mod_cast yn)
    have rx : r≤x := div_le_self xp.le (by exact_mod_cast yp)
    have wf := wp c N
    have fbig (t : ℝ) (ht : t ∈ Set.Icc r x) : f t*damping c N ≤ Real.exp 1*C := by
      have tp : 0<t := zero_lt_one.trans_le (r1'.trans ht.1)
      have jx : ⌊t⌋₊ ≤ N := by
        exact (Nat.floor_mono ht.2).trans_eq (Nat.floor_natCast N)
      have dj : D≤⌊t⌋₊ := by
        have rd : (D:ℝ)≤r := Nat.cast_div_le
        exact Nat.le_floor (rd.trans ht.1)
      have cmp := g.near_weight.trans (mul_le_mul_of_nonneg_left (wm cp.le dj) (Real.exp_pos 1).le)
      have mm := (hs _ (jx.trans nx)).trans (mul_le_mul_of_nonneg_left (Nat.floor_le tp.le) hC)
      dsimp only [f]
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ tp).mpr
      exact (mul_le_mul_of_nonneg_left cmp (abs_nonneg _)).trans (by
        nlinarith only [mul_le_mul_of_nonneg_left mm (Real.exp_pos 1).le])
    have i1 : (∫ t in (1:ℝ)..r, f t) ≤ r := by
      have e := intervalIntegral.integral_mono_on r1' (hInt 1 r le_rfl r1')
        (intervalIntegrable_const (c:=(1:ℝ))) (fun t ht' => fsmall t ht'.1)
      rw [intervalIntegral.integral_const,smul_eq_mul,mul_one] at e
      exact e.trans (by linarith)
    let Z := Real.exp 1*C
    have zp : 0≤Z := mul_nonneg (Real.exp_pos 1).le hC
    have i2 : (∫ t in r..x, f t) ≤ x*(Z/damping c N) := by
      have e := intervalIntegral.integral_mono_on rx (hInt r x r1' rx)
        (intervalIntegrable_const (c:=Z/damping c N)) (fun t ht => (le_div_iff₀ wf).mpr (fbig t ht))
      rw [intervalIntegral.integral_const,smul_eq_mul] at e
      exact e.trans (mul_le_mul_of_nonneg_right (by linarith) (div_nonneg zp wf.le))
    have it : (∫ t in (1:ℝ)..x, f t) ≤ r+x*(Z/damping c N) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hInt 1 r le_rfl r1') (hInt r x r1' rx)]
      exact add_le_add i1 i2
    have intB : (∫ t in (1:ℝ)..x, f t)/x*damping c N ≤ 1+Z := by
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ xp).mpr
      have ry : r*damping c N ≤ x := by
        dsimp only [r];rw [div_mul_eq_mul_div]
        exact (div_le_iff₀ y0).mpr (mul_le_mul_of_nonneg_left g.weight_le xp.le)
      have zz := div_mul_cancel₀ Z wf.ne'
      exact (mul_le_mul_of_nonneg_right it wf.le).trans (by nlinarith only [ry,congrArg (x*·) zz])
    have logB : Real.log x/x*damping c N ≤ 2 := by
      have sq := Real.sq_sqrt xp.le
      have rr := Real.sqrt_pos_of_pos xp
      have yy : (Y:ℝ)*(Y:ℝ)≤x := by dsimp only [x,Y];exact_mod_cast g.square_le
      have yr : (Y:ℝ) ≤ Real.sqrt x := by nlinarith only [yy,sq,rr,y0]
      have lg : Real.log x ≤ 2*Real.sqrt x := by
        calc Real.log x = 2*Real.log (Real.sqrt x) := by conv_lhs => rw [← sq,Real.log_pow,Nat.cast_ofNat]
             _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos rr]
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ xp).mpr
      have kk := mul_le_mul lg (g.weight_le.trans yr) wf.le (by positivity : 0≤2*Real.sqrt x)
      nlinarith only [kk,sq]
    have mB : |mert N|/x*damping c N ≤ C := by
      rw [div_mul_eq_mul_div];exact (div_le_iff₀ xp).mpr (hs N nx)
    have e := Helfgott.moebius_reciprocal_el_marraki_bound x hx
    rw [show ⌊x⌋₊=N from Nat.floor_natCast N] at e
    have eh : harm 1 N=∑ n ∈ Icc 1 N, (ArithmeticFunction.moebius n:ℝ)/n := by simp [harm]
    rw [eh]
    change |∑ n ∈ Icc 1 N, (ArithmeticFunction.moebius n:ℝ)/n| ≤
      |mert N|/x+(∫ t in (1:ℝ)..x, f t)/x+Real.log x/x at e
    apply (mul_le_mul_of_nonneg_right e wf.le).trans
    dsimp only [Z] at intB
    nlinarith only [mB,intB,logB,hC,Real.exp_pos 8,Real.exp_pos 1,mul_nonneg (Real.exp_pos 8).le hC]
  · have bound : |harm 1 N| ≤ 1 := Helfgott.coprime_mobius_reciprocal_le_one 1 N
    have w : damping c N ≤ Real.exp 8 := Real.exp_le_exp.mpr
      (by nlinarith only [lt_of_not_ge big,mul_nonneg (r0 N).le (sub_nonneg.mpr cs)])
    have h := mul_le_mul bound w (wp c N).le zero_le_one
    nlinarith only [h,hC,Real.exp_pos 1,mul_nonneg (Real.exp_pos 1).le hC,mul_nonneg (Real.exp_pos 8).le hC]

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

private def weight (q : ℕ) : ℝ := (if 2 ∣ q then 4 else 1) * (if 3 ∣ q then 4 else 1)

private theorem weightBounds (q : ℕ) : 1 ≤ weight q ∧ weight q ≤ 16 := by
  unfold weight
  split_ifs <;> norm_num

private theorem factorMono (l p q : ℕ) :
    (if l ∣ q then (4:ℝ) else 1) ≤ (if l ∣ p*q then 4 else 1) := by
  by_cases h : l ∣ q
  · simp [h,dvd_mul_of_dvd_right h p]
  · simp only [if_neg h]
    split_ifs <;> norm_num

private theorem weightMono (p q : ℕ) : weight q ≤ weight (p*q) := by
  apply mul_le_mul (factorMono 2 p q) (factorMono 3 p q) <;> split_ifs <;> norm_num

private theorem gain (p d : ℕ) (hp : p.Prime) (nd : ¬p ∣ d) :
    weight d + weight (p*d) ≤ weight (p*d)*Real.sqrt p := by
  have rt : (5/4:ℝ) ≤ Real.sqrt p := by
    have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    nlinarith only [h,Real.sqrt_nonneg (p:ℝ),Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) p)]
  have small (four : 4*weight d ≤ weight (p*d)) :
      weight d+weight (p*d) ≤ weight (p*d)*Real.sqrt p := by
    linarith only [four,mul_le_mul_of_nonneg_left rt (zero_le_one.trans (weightBounds (p*d)).1)]
  by_cases two : p=2
  · subst p
    apply small
    have oth := factorMono 3 2 d
    simp only [weight,nd,if_false,dvd_mul_right,if_true,one_mul]
    linarith only [oth]
  by_cases three : p=3
  · subst p
    apply small
    have oth := factorMono 2 3 d
    simp only [weight,nd,if_false,dvd_mul_right,if_true,mul_one]
    linarith only [oth]
  have lb : (4:ℝ) ≤ p := by exact_mod_cast (by have := hp.two_le;omega : 4≤p)
  have r2 : (2:ℝ) ≤ Real.sqrt p := by
    nlinarith only [lb,Real.sqrt_nonneg (p:ℝ),Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) p)]
  linarith only [weightMono p d,mul_le_mul_of_nonneg_left r2 (zero_le_one.trans (weightBounds (p*d)).1)]

private theorem allQ (c K : ℝ) (cp : 0<c) (cs : c≤1/2) (X : ℕ) (hK : 0≤K) (baseCase : ∀ U : ℕ, U≤X → |harm 1 U| * damping c U ≤ K)
    (q : ℕ) (hq : 0<q) : ∀ U : ℕ, U≤X → |harm q U| * damping c U ≤ K*weight q*Real.sqrt q := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases h1 : q=1
    · subst q
      simpa [weight] using baseCase
    obtain ⟨p,hp,d,rfl⟩ := Nat.exists_prime_and_dvd h1
    have hd : 0<d := Nat.pos_of_ne_zero (by rintro rfl; simp at hq)
    have lt : d<p*d := by simpa only [one_mul] using (Nat.mul_lt_mul_right hd).mpr hp.one_lt
    have hb := ih d lt hd
    by_cases divides : p ∣ d
    · have he (n : ℕ) : n.Coprime (p*d) ↔ n.Coprime d :=
        ⟨fun h => (Nat.coprime_mul_iff_right.mp h).2,fun h => Nat.coprime_mul_iff_right.mpr ⟨h.coprime_dvd_right divides,h⟩⟩
      intro U ux
      have eq : harm (p*d) U = harm d U := by simp only [harm,he]
      rw [eq]
      exact (hb U ux).trans (mul_le_mul (mul_le_mul_of_nonneg_left (weightMono p d) hK)
        (Real.sqrt_le_sqrt (by exact_mod_cast lt.le)) (Real.sqrt_nonneg _)
        (mul_nonneg hK (zero_le_one.trans (weightBounds _).1)))
    · intro U
      induction U using Nat.strong_induction_on with
      | h U ihU =>
        intro ux
        by_cases zero : U=0
        · subst U
          simp only [harm,Icc_eq_empty_of_lt (by decide : 0<1),sum_empty,abs_zero,zero_mul]
          exact mul_nonneg (mul_nonneg hK (zero_le_one.trans (weightBounds _).1)) (Real.sqrt_nonneg _)
        have small := ihU (U/p) (Nat.div_lt_self (Nat.pos_of_ne_zero zero) hp.one_lt) ((Nat.div_le_self U p).trans ux)
        have hp0 : (0:ℝ)<p := by exact_mod_cast hp.pos
        have shrink : |harm (p*d) (U/p)| *damping c U / p ≤ K*weight (p*d)*Real.sqrt d := by
          apply (div_le_iff₀ hp0).mpr
          have h := mul_le_mul_of_nonneg_right small (Real.sqrt_nonneg (p:ℝ))
          rw [Nat.cast_mul,Real.sqrt_mul hp0.le] at h
          have sq := Real.sq_sqrt hp0.le
          exact (mul_le_mul_of_nonneg_left (wshift cp.le cs U p hp.pos) (abs_nonneg _)).trans (by
            nlinarith only [h,congrArg (fun z : ℝ => K*weight (p*d)*Real.sqrt d*z) sq])
        have step := mul_le_mul_of_nonneg_right (primeStep p d U hp) (wp c U).le
        apply step.trans
        rw [add_mul,div_mul_eq_mul_div]
        apply (add_le_add (hb U ux) shrink).trans
        rw [Nat.cast_mul,Real.sqrt_mul hp0.le]
        have g := mul_le_mul_of_nonneg_left (gain p d hp divides) (mul_nonneg hK (Real.sqrt_nonneg (d:ℝ)))
        linarith only [g]

theorem solution : ∃ J : ℝ, 0≤J ∧ ∀ (c C : ℝ), 0<c → c≤1/2 → 0≤C → ∀ X : ℕ,
    (∀ j : ℕ, j≤X → |residue ((1:(ZMod 1)ˣ):ZMod 1) j| * damping c j ≤ C*j) →
    ∀ (q : ℕ) [NeZero q] (U : ℕ), U≤X →
      |GRH.reducedMoebiusHarmonic q U| * damping c U ≤ J*(C+1)*Real.sqrt q := by
  let L := Real.exp 8+Real.exp 1+8
  have lp : 0≤L := by dsimp [L];positivity
  refine ⟨16*L,by positivity,?_⟩
  intro c C cp cs hC X hm q _ U ux
  let K := L*(C+1)
  have k0 : 0≤K := by dsimp [K];positivity
  have b : ∀ u : ℕ, u≤X → |harm 1 u| * damping c u ≤ K := base c C cp cs hC X hm
  have eq : GRH.reducedMoebiusHarmonic q U=harm q U := by
    unfold GRH.reducedMoebiusHarmonic harm
    rw [show Icc 1 U = Ioc 0 U by ext n;simp;omega]
    simp only [ZMod.isUnit_iff_coprime]
  rw [eq]
  apply (allQ c K cp cs X k0 b q (NeZero.pos q) U ux).trans
  have ww := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (weightBounds q).2 k0) (Real.sqrt_nonneg (q:ℝ))
  dsimp only [K] at ww
  linarith only [ww]
