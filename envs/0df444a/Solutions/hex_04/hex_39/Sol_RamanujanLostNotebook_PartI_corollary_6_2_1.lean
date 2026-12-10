-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.corollary_6_2_1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:32:55.623897+00:00
-- url     : https://prove2.me/submissions/c0146afb-a044-4e5b-b225-3a0ae11dd211

import Definitions.hex_fa.hex_45.Def_RamanujanLostNotebook_PartI_ch06_ch6Continuants
import Definitions.hex_fc.hex_55.Def_RamanujanLostNotebook_PartI_ch06_ch6HasCF
import Definitions.hex_40.hex_f5.Def_RamanujanLostNotebook_PartI_ch06_ch6MainNum
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_04.hex_15.Def_RNotes_PartII_Chapter07_EulerExpansion
import Definitions.hex_80.hex_7b.Def_RNotes_PartII_Chapter01_Entry_1_7_3
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.corollary_6_2_1`

Title: Special continued fraction 1.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Corollary 6.2.1, p. 150, eq. (6.2.22).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

open Filter
open scoped BigOperators Topology
open RNotes

noncomputable section

private abbrev c621P := RNotes.qPochhammerInfinity
private abbrev c621D (q : ℂ) (n : ℕ) : ℂ := RNotes.Upstream.finiteQPoch q q n

-- W_m = (-q^(m+1);q)_infinity.
private def c621W (q : ℂ) (m : ℕ) : ℂ := c621P (-q * q^m) q

private theorem c621W_step (q : ℂ) (hq : ‖q‖ < 1) (m : ℕ) :
    c621W q m = (1+q^(m+1))*c621W q (m+1) := by
  have h := RNotes.qPochhammerInfinity_one_step (-q*q^m) q hq
  have hfac : 1-(-q*q^m) = 1+q^(m+1) := by
    rw [pow_succ q m] <;> ring
  have harg : (-q*q^m)*q = -q*q^(m+1) := by
    rw [pow_succ q m] <;> ring
  rw [hfac,harg] at h
  change RNotes.qPochhammerInfinity (-q*q^m) q =
    (1+q^(m+1))*RNotes.qPochhammerInfinity (-q*q^(m+1)) q
  exact h

private theorem c621W_lim (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (c621W q) atTop (𝓝 1) :=
  RNotes.tendsto_qPochhammerInfinity_parameter_qpow (-q) q hq

private def c621Term (q : ℂ) (m r k : ℕ) : ℂ :=
  q^(k*k+r*k) * c621W q (m+k) / c621D q k

private def c621H (q : ℂ) (m r : ℕ) : ℂ := ∑' k : ℕ, c621Term q m r k

private theorem c621_bounds (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧
      (∀ k : ℕ, ‖(c621D q k)⁻¹‖ ≤ C) ∧ (∀ m : ℕ, ‖c621W q m‖ ≤ K) := by
  obtain ⟨C,hC0,hC⟩ := RNotes.PartII.Chapter07.EulerExpansion.inv_bound q hq
  obtain ⟨K,hK⟩ := (Metric.isBounded_range_of_tendsto
    (c621W q) (c621W_lim q hq)).exists_norm_le
  exact ⟨C,K,hC0,(norm_nonneg _).trans (hK _ ⟨0,rfl⟩),hC,
    fun m => hK _ ⟨m,rfl⟩⟩

private theorem c621_term_bound (q : ℂ) (hq : ‖q‖ < 1) (C K : ℝ)
    (hC0 : 0 ≤ C) (hK0 : 0 ≤ K)
    (hC : ∀ k, ‖(c621D q k)⁻¹‖ ≤ C) (hK : ∀ m, ‖c621W q m‖ ≤ K)
    (m r k : ℕ) :
    ‖c621Term q m r k‖ ≤ (C*K)*‖q‖^k := by
  have hk : k ≤ k*k+r*k := by
    by_cases hz : k=0
    · simp [hz]
    · have hh := Nat.mul_le_mul_left k (show 1 ≤ k by omega)
      rw [mul_one] at hh
      omega
  have hp : ‖q‖^(k*k+r*k) ≤ ‖q‖^k :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le hk
  rw [c621Term,div_eq_mul_inv,norm_mul,norm_mul,norm_pow]
  calc
    _ ≤ (‖q‖^k*K)*C :=
      mul_le_mul (mul_le_mul hp (hK (m+k)) (norm_nonneg _) (by positivity))
        (hC k) (norm_nonneg _) (by positivity)
    _ = _ := by ring

private theorem c621_summable (q : ℂ) (hq : ‖q‖ < 1) (m r : ℕ) :
    Summable (c621Term q m r) := by
  obtain ⟨C,K,hC0,hK0,hC,hK⟩ := c621_bounds q hq
  exact Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (C*K))
    (c621_term_bound q hq C K hC0 hK0 hC hK m r)

-- The two elementary shift identities of the normalized series.
private theorem c621H_bshift (q : ℂ) (hq : ‖q‖ < 1) (m r : ℕ) :
    c621H q m r = c621H q (m+1) r + q^(m+1)*c621H q (m+1) (r+1) := by
  unfold c621H
  rw [← tsum_mul_left, ← (c621_summable q hq (m+1) r).tsum_add
    ((c621_summable q hq (m+1) (r+1)).mul_left (q^(m+1)))]
  apply tsum_congr
  intro k
  have hi : m+k+1 = m+1+k := by omega
  have hpow : q^(m+k+1) = q^(m+1)*q^k := by
    rw [← pow_add,hi]
  have he : q^(k*k+(r+1)*k) = q^(k*k+r*k)*q^k := by
    rw [← pow_add]
    congr 1
    ring
  simp only [c621Term]
  rw [c621W_step q hq (m+k),hpow,hi,he]
  ring

private theorem c621H_lshift (q : ℂ) (hq : ‖q‖ < 1) (m r : ℕ) :
    c621H q m r = c621H q m (r+1) + q^(r+1)*c621H q (m+1) (r+2) := by
  have hs := c621_summable q hq m r
  have ht := c621_summable q hq m (r+1)
  have hdiff : c621H q m r - c621H q m (r+1) =
      q^(r+1)*c621H q (m+1) (r+2) := by
    unfold c621H
    rw [← hs.tsum_sub ht, (hs.sub ht).tsum_eq_zero_add]
    have hz : c621Term q m r 0 - c621Term q m (r+1) 0 = 0 := by
      simp [c621Term]
    rw [hz,zero_add,← tsum_mul_left]
    apply tsum_congr
    intro k
    have hD : c621D q k ≠ 0 := RNotes.finiteEulerPochhammer_ne_zero q hq k
    have hf : 1-q*q^k ≠ 0 := RNotes.eulerPochhammerFactor_ne_zero q hq k
    have hidx : m+(k+1) = m+1+k := by omega
    have hpow1 : q^((k+1)*(k+1)+r*(k+1)) =
        q^(r+1)*q^(k*k+(r+2)*k) := by
      rw [← pow_add]
      congr 1
      ring
    have hpow2 : q^((k+1)*(k+1)+(r+1)*(k+1)) =
        q^(r+1)*q^(k*k+(r+2)*k)*(q*q^k) := by
      rw [show q*q^k=q^(k+1) by rw [pow_succ'],← pow_add,← pow_add]
      congr 1
      ring
    simp only [c621Term,hidx,hpow1,hpow2,c621D,RNotes.Upstream.finiteQPoch_succ]
    field_simp [hD,hf] <;> ring
  linear_combination hdiff

private theorem c621H_even_shift (q : ℂ) (hq : ‖q‖ < 1) (m r : ℕ) :
    c621H q m (r+1) = c621H q (m+1) (r+2) +
      (q^(m+1)+q^(r+2))*c621H q (m+1) (r+3) := by
  have h1 := c621H_bshift q hq m (r+1)
  have h2 := c621H_lshift q hq (m+1) (r+1)
  have h3 := c621H_lshift q hq (m+1) (r+2)
  have h4 := c621H_bshift q hq (m+1) (r+3)
  simp only [Nat.add_assoc] at h1 h2 h3 h4
  simp only [pow_add,pow_one] at h1 h2 h3 h4 ⊢
  linear_combination h1 + h2 + (q^m*q)*h3 - (q^r*q^2)*h4

private abbrev c621u (q : ℂ) := ch6MainNum 0 1 1 q
private def c621T (q : ℂ) (n : ℕ) : ℂ := c621H q (n/2) n

-- The series solve the exact backwards continuant equation at every index.
private theorem c621T_rec (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    c621T q n = c621T q (n+1) + c621u q (n+1)*c621T q (n+2) := by
  by_cases he : n%2=0
  · obtain ⟨m,rfl⟩ : ∃ m : ℕ, n=2*m := ⟨n/2,by omega⟩
    have h0 : (2*m)/2=m := by omega
    have h1 : (2*m+1)/2=m := by omega
    have h2 : (2*m+2)/2=m+1 := by omega
    have hu : c621u q (2*m+1) = q^(2*m+1) := by
      simp [c621u,ch6MainNum,show (2*m+1)%2=1 by omega]
    simpa only [c621T,h0,h1,h2,hu] using c621H_lshift q hq m (2*m)
  · obtain ⟨m,rfl⟩ : ∃ m : ℕ, n=2*m+1 := ⟨n/2,by omega⟩
    have h1 : (2*m+1)/2=m := by omega
    have h2 : (2*m+2)/2=m+1 := by omega
    have h3 : (2*m+3)/2=m+1 := by omega
    have hu : c621u q (2*m+2) = q^(m+1)+q^(2*m+2) := by
      simp [c621u,ch6MainNum,show (2*m+2)%2=0 by omega,h2]
    simpa only [c621T,h1,h2,h3,hu] using c621H_even_shift q hq m (2*m)

private theorem c621T_lim (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (c621T q) atTop (𝓝 1) := by
  obtain ⟨C,K,hC0,hK0,hC,hK⟩ := c621_bounds q hq
  let g : ℕ → ℂ := fun k => if k=0 then 1 else 0
  have hg : HasSum g 1 := hasSum_ite_eq (0:ℕ) (1:ℂ)
  have hlim (k : ℕ) :
      Tendsto (fun n : ℕ => c621Term q (n/2) n k) atTop (𝓝 (g k)) := by
    have hidx : Tendsto (fun n : ℕ => n/2+k) atTop atTop :=
      tendsto_atTop_atTop.2 fun b => ⟨2*b,fun n hn => by omega⟩
    have hw := (c621W_lim q hq).comp hidx
    by_cases hk : k=0
    · subst k
      simpa [c621Term,c621D,g,Function.comp_def,RNotes.Upstream.finiteQPoch_zero] using hw
    · have hidx' : Tendsto (fun n : ℕ => k*k+n*k) atTop atTop := by
        refine tendsto_atTop_atTop.2 (fun b => ⟨b,fun n hn => ?_⟩)
        have hh := Nat.mul_le_mul_left n (show 1≤k by omega)
        rw [mul_one] at hh
        omega
      have hp := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp hidx'
      have h := (hp.mul hw).div_const (c621D q k)
      simpa [c621Term,g,hk,Function.comp_def] using h
  have hh := tendsto_tsum_of_dominated_convergence
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (C*K))
    hlim (Filter.Eventually.of_forall fun n k =>
      c621_term_bound q hq C K hC0 hK0 hC hK (n/2) n k)
  rw [hg.tsum_eq] at hh
  exact hh

-- A summable bound for the partial numerators, including the two parities.
private theorem c621u_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ‖c621u q (n+1)‖) := by
  let r : ℝ := Real.sqrt ‖q‖
  have hr0 : 0≤r := Real.sqrt_nonneg _
  have hr2 : r^2=‖q‖ := Real.sq_sqrt (norm_nonneg q)
  have hr : r<1 := by
    by_contra! hn
    nlinarith [mul_nonneg (show 0≤r-1 by linarith) hr0]
  have hp (n e : ℕ) (he : n≤2*e) : ‖q^e‖ ≤ r^n := by
    rw [norm_pow,← hr2,← pow_mul]
    exact pow_le_pow_of_le_one hr0 hr.le he
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    ((summable_geometric_of_lt_one hr0 hr).mul_left 2)
  intro n
  have h1 := hp n (n+1) (by omega)
  have h2 := hp n ((n+1)/2) (by omega)
  unfold c621u ch6MainNum
  split_ifs
  · simp only [zero_mul,one_mul,zero_add]
    linarith [pow_nonneg hr0 n]
  · simp only [one_mul]
    calc
      _ ≤ ‖q^((n+1)/2)‖+‖q^(n+1)‖ := norm_add_le _ _
      _ ≤ _ := by linarith

private abbrev c621S (q : ℂ) (n : ℕ) :=
  ch6Continuants (c621u q) (fun _ => 1) n

private theorem c621S_step (q : ℂ) (n : ℕ) :
    c621S q (n+1) =
      (((c621S q n).1.2, (c621S q n).1.2+c621u q (n+1)*(c621S q n).1.1),
       ((c621S q n).2.2, (c621S q n).2.2+c621u q (n+1)*(c621S q n).2.1)) := by
  change ch6Continuants (c621u q) (fun _ => 1) (n+1) = _
  rw [ch6Continuants]
  simp only [one_mul]

private theorem c621_invariants (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    ((c621S q n).1.2*c621T q (n+1) +
      (c621S q n).1.1*(c621u q (n+1)*c621T q (n+2)) = c621T q 0) ∧
    ((c621S q n).2.2*c621T q (n+1) +
      (c621S q n).2.1*(c621u q (n+1)*c621T q (n+2)) = c621T q 1) := by
  induction n with
  | zero =>
    constructor
    · simpa [c621S,ch6Continuants] using (c621T_rec q hq 0).symm
    · simp [c621S,ch6Continuants]
  | succ n ih =>
    rw [c621S_step]
    simp only [Prod.fst,Prod.snd]
    constructor
    · calc
        _ = (c621S q n).1.2*c621T q (n+1) +
              (c621S q n).1.1*(c621u q (n+1)*c621T q (n+2)) := by
                rw [c621T_rec q hq (n+1)]
                ring
        _ = _ := ih.1
    · calc
        _ = (c621S q n).2.2*c621T q (n+1) +
              (c621S q n).2.1*(c621u q (n+1)*c621T q (n+2)) := by
                rw [c621T_rec q hq (n+1)]
                ring
        _ = _ := ih.2

private def c621M (q : ℂ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, (1+‖c621u q (j+1)‖)

private theorem c621M_nonneg (q : ℂ) (n : ℕ) : 0≤c621M q n := by
  unfold c621M
  exact Finset.prod_nonneg fun j _ => by positivity

private theorem c621M_step (q : ℂ) (n : ℕ) :
    c621M q (n+1) = c621M q n*(1+‖c621u q (n+1)‖) := by
  simp only [c621M,Finset.prod_range_succ]

private theorem c621S_bound (q : ℂ) (n : ℕ) :
    ‖(c621S q n).1.1‖ ≤ c621M q n ∧ ‖(c621S q n).1.2‖ ≤ c621M q n ∧
    ‖(c621S q n).2.1‖ ≤ c621M q n ∧ ‖(c621S q n).2.2‖ ≤ c621M q n := by
  induction n with
  | zero => simp [c621S,ch6Continuants,c621M]
  | succ n ih =>
    have hm : c621M q n ≤ c621M q (n+1) := by
      rw [c621M_step]
      nlinarith [mul_nonneg (c621M_nonneg q n) (norm_nonneg (c621u q (n+1)))]
    have hadd (x y : ℂ) (hx : ‖x‖ ≤ c621M q n) (hy : ‖y‖ ≤ c621M q n) :
        ‖x+c621u q (n+1)*y‖ ≤ c621M q (n+1) := by
      calc
        _ ≤ ‖x‖+‖c621u q (n+1)‖*‖y‖ := by
          simpa only [norm_mul] using norm_add_le x (c621u q (n+1)*y)
        _ ≤ c621M q n+‖c621u q (n+1)‖*c621M q n :=
          add_le_add hx (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
        _ = _ := by rw [c621M_step]; ring
    rw [c621S_step]
    exact ⟨ih.2.1.trans hm,hadd _ _ ih.2.1 ih.1,ih.2.2.2.trans hm,
      hadd _ _ ih.2.2.2 ih.2.2.1⟩

private theorem c621M_bound (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0≤C ∧ ∀ n, c621M q n ≤ C := by
  have hs : Summable (fun n : ℕ => ‖(‖c621u q (n+1)‖ : ℝ)‖) := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] using c621u_summable q hq
  have hm := (multipliable_one_add_of_summable hs).tendsto_prod_tprod_nat
  obtain ⟨C,hC⟩ := (Metric.isBounded_range_of_tendsto (c621M q) hm).exists_norm_le
  have hh (n : ℕ) : c621M q n ≤ C := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (c621M_nonneg q n)] using hC _ ⟨n,rfl⟩
  exact ⟨C,(c621M_nonneg q 0).trans (hh 0),hh⟩

-- A bounded preceding continuant multiplied by the vanishing next numerator
-- has a vanishing contribution to the invariant.
private theorem c621_extract (q : ℂ) (hq : ‖q‖ < 1) (a b : ℕ → ℂ) (z : ℂ)
    (C : ℝ) (hC0 : 0≤C) (hC : ∀ n, ‖b n‖≤C)
    (hinv : ∀ n, a n*c621T q (n+1) +
      b n*(c621u q (n+1)*c621T q (n+2))=z) :
    Tendsto a atTop (𝓝 z) := by
  have ht := c621T_lim q hq
  obtain ⟨K,hK⟩ := (Metric.isBounded_range_of_tendsto (c621T q) ht).exists_norm_le
  have hK0 : 0≤K := (norm_nonneg _).trans (hK _ ⟨0,rfl⟩)
  have hK' (n : ℕ) : ‖c621T q n‖≤K := hK _ ⟨n,rfl⟩
  have hu := (c621u_summable q hq).tendsto_atTop_zero
  have herr : Tendsto (fun n : ℕ => b n*(c621u q (n+1)*c621T q (n+2))) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero,norm_mul]
    have hbound : Tendsto (fun n : ℕ => (C*K)*‖c621u q (n+1)‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using hu.const_mul (C*K)
    apply squeeze_zero' (Filter.Eventually.of_forall fun _ => by positivity) ?_ hbound
    apply Filter.Eventually.of_forall
    intro n
    calc
      _ ≤ C*(‖c621u q (n+1)‖*K) :=
        mul_le_mul (hC n) (mul_le_mul_of_nonneg_left (hK' (n+2)) (norm_nonneg _))
          (by positivity) hC0
      _ = _ := by ring
  have hprod : Tendsto (fun n : ℕ => a n*c621T q (n+1)) atTop (𝓝 z) := by
    have h := (tendsto_const_nhds (x:=z)).sub herr
    rw [sub_zero] at h
    apply h.congr
    intro n
    linear_combination -(hinv n)
  have ht1 : Tendsto (fun n : ℕ => c621T q (n+1)) atTop (𝓝 1) :=
    ht.comp (tendsto_atTop_atTop.2 fun N => ⟨N,fun n hn => by omega⟩)
  have hd := hprod.div ht1 (one_ne_zero : (1:ℂ)≠0)
  rw [div_one] at hd
  refine Filter.Tendsto.congr' ?_ hd
  filter_upwards [ht1.eventually_ne (one_ne_zero : (1:ℂ)≠0)] with n hn
  change (a n*c621T q (n+1))/c621T q (n+1) = a n
  exact mul_div_cancel_right₀ _ hn

-- Evaluation of the two initial tails by Euler's established product identity.
private theorem c621_tri (k : ℕ) :
    2*RNotes.PartII.Chapter01.Entry_1_6_1.backwardTriangular k = k*(k-1) := by
  unfold RNotes.PartII.Chapter01.Entry_1_6_1.backwardTriangular
  have hmod : (k*(k-1))%2=0 := by
    cases k with
    | zero => simp
    | succ n =>
      rw [show (n+1)-1=n by omega,Nat.mul_mod]
      by_cases hn : n%2=0
      · simp [hn]
      · have h : (n+1)%2=0 := by omega
        simp [Nat.succ_eq_add_one,h]
  have h := Nat.mod_add_div (k*(k-1)) 2
  rw [hmod,zero_add] at h
  exact h

private theorem c621_euler (q : ℂ) (hq : ‖q‖ < 1) (r : ℕ) :
    (∑' k : ℕ, q^(k*k+r*k)/c621D (q^2) k) =
      c621P (-(q^(r+1))) (q^2) := by
  have hq2 : ‖q^2‖<1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  change (∑' k : ℕ, q^(k*k+r*k)/c621D (q^2) k) =
    RNotes.qPochhammerInfinity (-(q^(r+1))) (q^2)
  rw [← RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductSeries_eq_product
    (q^2) (-(q^(r+1))) hq2]
  unfold RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductSeries
  apply tsum_congr
  intro k
  have hs : (-1:ℂ)^k*(-(q^(r+1)))^k = (q^(r+1))^k := by
    rw [← mul_pow]
    simp
  have ht := c621_tri k
  have he : (r+1)*k+2*RNotes.PartII.Chapter01.Entry_1_6_1.backwardTriangular k =
      k*k+r*k := by
    rw [ht]
    cases k with
    | zero => simp
    | succ k => rw [show (k+1)-1=k by omega]; ring
  simp only [RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductTerm,c621D]
  rw [hs, ← pow_mul q (r+1) k,
    ← pow_mul q 2 (RNotes.PartII.Chapter01.Entry_1_6_1.backwardTriangular k),
    ← pow_add q ((r+1)*k) (2*RNotes.PartII.Chapter01.Entry_1_6_1.backwardTriangular k),
    he]

private theorem c621H_eval (q : ℂ) (hq : ‖q‖ < 1) (r : ℕ) :
    c621H q 0 r = c621W q 0 * c621P (-(q^(r+1))) (q^2) := by
  rw [← c621_euler q hq r,← tsum_mul_left]
  unfold c621H
  apply tsum_congr
  intro k
  have hw : c621W q 0 = RNotes.Upstream.finiteQPoch (-q) q k*c621W q k := by
    simpa [c621W] using RNotes.qPochhammerInfinity_eq_finite_mul_shift (-q) q hq k
  have hd : c621D q k*RNotes.Upstream.finiteQPoch (-q) q k = c621D (q^2) k :=
    RNotes.finiteQPoch_mul_neg q q k
  have hd0 : c621D q k ≠ 0 := RNotes.finiteEulerPochhammer_ne_zero q hq k
  have hn : RNotes.Upstream.finiteQPoch (-q) q k ≠ 0 :=
    RNotes.finiteQPoch_ne_zero_of_norm_lt_one (-q) q (by simpa using hq) hq k
  simp only [c621Term,zero_add]
  rw [hw,← hd]
  field_simp [hd0,hn] <;> ring

private theorem c621_product_ratio (q : ℂ) (hq : ‖q‖ < 1) :
    c621T q 1 / c621T q 0 =
      c621P q (q^2) / c621P (q^2) (q^4)^2 := by
  have hq2 : ‖q^2‖<1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hq4 : ‖q^4‖<1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hW : c621W q 0 ≠ 0 := by
    simpa [c621W] using RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one
      (-q) q (by simpa using hq) hq
  have hN : c621P (-q) (q^2) ≠ 0 :=
    RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one (-q) (q^2) (by simpa using hq) hq2
  have h24 : c621P (q^2) (q^4) ≠ 0 :=
    RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one (q^2) (q^4) hq2 hq4
  have h44 : c621P (q^4) (q^4) ≠ 0 :=
    RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one (q^4) (q^4) hq4 hq4
  have hpow : (q^(2:ℕ))^(2:ℕ) = q^(4:ℕ) := by ring
  have hmul : q^(2:ℕ)*q^(2:ℕ) = q^(4:ℕ) := by ring
  have hp1 : c621P q (q^2)*c621P (-q) (q^2) = c621P (q^2) (q^4) := by
    have h := RNotes.qPochhammerInfinity_mul_neg q (q^2) hq2
    rw [hpow] at h
    exact h
  have hp2 : c621P (q^2) (q^2)*c621P (-(q^2)) (q^2) = c621P (q^4) (q^4) := by
    have h := RNotes.qPochhammerInfinity_mul_neg (q^2) (q^2) hq2
    rw [hpow] at h
    exact h
  have hp3 : c621P (q^2) (q^2) = c621P (q^2) (q^4)*c621P (q^4) (q^4) := by
    have h := RNotes.qPochhammerInfinity_even_odd (q^2) (q^2) hq2
    rw [hpow,hmul] at h
    exact h
  rw [hp3] at hp2
  have hp4 : c621P (-(q^2)) (q^2)*c621P (q^2) (q^4)=1 := by
    apply mul_right_cancel₀ h44
    calc
      _ = c621P (q^2) (q^4)*c621P (q^4) (q^4)*c621P (-(q^2)) (q^2) := by ring
      _ = _ := by rw [hp2,one_mul]
  have hT0 : c621T q 0 = c621W q 0*c621P (-q) (q^2) := by
    simpa [c621T] using c621H_eval q hq 0
  have hT1 : c621T q 1 = c621W q 0*c621P (-(q^2)) (q^2) := by
    simpa [c621T] using c621H_eval q hq 1
  rw [hT0,hT1]
  calc
    _ = c621P (-(q^2)) (q^2)/c621P (-q) (q^2) := by
      field_simp [hW,hN] <;> ring
    _ = _ := by
      have hc : c621P (-(q^2)) (q^2)*c621P (q^2) (q^4)^2 =
          c621P q (q^2)*c621P (-q) (q^2) := by
        calc
          _ = (c621P (-(q^2)) (q^2)*c621P (q^2) (q^4))*
              c621P (q^2) (q^4) := by
                rw [pow_two (c621P (q^2) (q^4)), ← mul_assoc]
          _ = c621P (q^2) (q^4) := by rw [hp4,one_mul]
          _ = _ := hp1.symm
      exact (div_eq_div_iff hN (pow_ne_zero 2 h24)).2 hc

private theorem c621T_zero_ne (q : ℂ) (hq : ‖q‖ < 1) : c621T q 0 ≠ 0 := by
  have hq2 : ‖q^2‖<1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have h0 : c621T q 0 = c621W q 0*c621P (-q) (q^2) := by
    simpa [c621T] using c621H_eval q hq 0
  rw [h0]
  apply mul_ne_zero
  · simpa [c621W] using RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one
      (-q) q (by simpa using hq) hq
  · exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one
      (-q) (q^2) (by simpa using hq) hq2

end

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open Filter
open scoped BigOperators Topology
open RNotes
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    ch6HasCF true 1 (ch6MainNum 0 1 1 q) (fun _ => 1)
      (qPochInf q (q ^ 2) / qPochInf (q ^ 2) (q ^ 4) ^ 2) := by
  obtain ⟨C,hC0,hC⟩ := c621M_bound q hq
  have ha : Tendsto (fun n : ℕ => (c621S q n).1.2) atTop (𝓝 (c621T q 0)) :=
    c621_extract q hq (fun n => (c621S q n).1.2) (fun n => (c621S q n).1.1)
      (c621T q 0) C hC0 (fun n => (c621S_bound q n).1.trans (hC n))
      (fun n => (c621_invariants q hq n).1)
  have hb : Tendsto (fun n : ℕ => (c621S q n).2.2) atTop (𝓝 (c621T q 1)) :=
    c621_extract q hq (fun n => (c621S q n).2.2) (fun n => (c621S q n).2.1)
      (c621T q 1) C hC0 (fun n => (c621S_bound q n).2.2.1.trans (hC n))
      (fun n => (c621_invariants q hq n).2)
  have hne := c621T_zero_ne q hq
  have hlim := hb.div ha hne
  rw [c621_product_ratio q hq] at hlim
  unfold ch6HasCF
  simp only [if_true,one_mul]
  exact ⟨ha.eventually_ne hne,hlim⟩
