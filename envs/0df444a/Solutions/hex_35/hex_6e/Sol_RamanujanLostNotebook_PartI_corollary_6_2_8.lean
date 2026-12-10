-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.corollary_6_2_8
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:33:20.772782+00:00
-- url     : https://prove2.me/submissions/0d40c698-7cff-471b-bd1c-95e26dce030f

import Definitions.hex_fa.hex_45.Def_RamanujanLostNotebook_PartI_ch06_ch6Continuants
import Definitions.hex_fc.hex_55.Def_RamanujanLostNotebook_PartI_ch06_ch6HasCF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_cd.hex_e5.Def_RNotes_PartII_Chapter01_Entry_1_7_12
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.corollary_6_2_8`

Title: Special continued fraction 8.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Corollary 6.2.8, p. 154, eq. (6.2.38).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

open RNotes RNotes.PartII.Chapter01
open Filter
open scoped BigOperators Topology

noncomputable section

private def c628W (b q : ℂ) (m : ℕ) : ℂ :=
  qPochhammerInfinity ((-b*q)*q^m) q

private theorem c628W_step (b q : ℂ) (hq : ‖q‖ < 1) (m : ℕ) :
    c628W b q m = (1+b*q^(m+1))*c628W b q (m+1) := by
  have h := qPochhammerInfinity_one_step ((-b*q)*q^m) q hq
  have hf : 1-(-b*q)*q^m = 1+b*q^(m+1) := by
    rw [pow_succ] <;> ring
  have ha : ((-b*q)*q^m)*q = (-b*q)*q^(m+1) := by
    rw [pow_succ] <;> ring
  rw [hf,ha] at h
  unfold c628W
  exact h

private theorem c628W_lim (b q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (c628W b q) atTop (𝓝 1) :=
  tendsto_qPochhammerInfinity_parameter_qpow (-b*q) q hq

private def c628Term (b l q : ℂ) (m r k : ℕ) : ℂ :=
  l^k * q^(k*k+r*k) * c628W b q (m+k) / Upstream.finiteQPoch q q k

private def c628H (b l q : ℂ) (m r : ℕ) : ℂ :=
  ∑' k : ℕ, c628Term b l q m r k

private theorem c628Term_factor (b l q : ℂ) (m r k : ℕ) :
    c628Term b l q m r k =
      Entry_1_6_1.squareTerm l q k * q^(r*k) * c628W b q (m+k) := by
  unfold c628Term Entry_1_6_1.squareTerm
  rw [show k^2=k*k by ring, pow_add q (k*k) (r*k)]
  ring

private theorem c628W_bound (b q : ℂ) (hq : ‖q‖ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m : ℕ, ‖c628W b q m‖ ≤ K := by
  obtain ⟨K,hK⟩ := (Metric.isBounded_range_of_tendsto
    (c628W b q) (c628W_lim b q hq)).exists_norm_le
  exact ⟨K,(norm_nonneg _).trans (hK _ ⟨0,rfl⟩),
    fun m => hK _ ⟨m,rfl⟩⟩

private theorem c628Term_bound (b l q : ℂ) (hq : ‖q‖ < 1)
    (K : ℝ) (hK0 : 0 ≤ K) (hK : ∀ m, ‖c628W b q m‖ ≤ K)
    (m r k : ℕ) :
    ‖c628Term b l q m r k‖ ≤ K * ‖Entry_1_6_1.squareTerm l q k‖ := by
  have hp : ‖q^(r*k)‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg q) hq.le
  rw [c628Term_factor,norm_mul,norm_mul]
  calc
    _ ≤ (‖Entry_1_6_1.squareTerm l q k‖ * 1) * K :=
      mul_le_mul (mul_le_mul_of_nonneg_left hp (norm_nonneg _))
        (hK (m+k)) (norm_nonneg _) (by positivity)
    _ = _ := by ring

private theorem c628_summable (b l q : ℂ) (hq : ‖q‖ < 1) (m r : ℕ) :
    Summable (c628Term b l q m r) := by
  obtain ⟨K,hK0,hK⟩ := c628W_bound b q hq
  have hs : Summable (Entry_1_6_1.squareTerm l q) :=
    Entry_1_6_1.squareTerm_summable l q hq
  exact Summable.of_norm_bounded (hs.norm.mul_left K)
    (c628Term_bound b l q hq K hK0 hK m r)

-- Removing the first factor of the infinite product shifts m.
private theorem c628H_bshift (b l q : ℂ) (hq : ‖q‖ < 1) (m r : ℕ) :
    c628H b l q m r =
      c628H b l q (m+1) r + (b*q^(m+1))*c628H b l q (m+1) (r+1) := by
  unfold c628H
  rw [← tsum_mul_left, ← (c628_summable b l q hq (m+1) r).tsum_add
    ((c628_summable b l q hq (m+1) (r+1)).mul_left (b*q^(m+1)))]
  apply tsum_congr
  intro k
  have hi : m+k+1 = m+1+k := by omega
  have hpow : q^(m+k+1) = q^(m+1)*q^k := by
    rw [← pow_add,hi]
  have he : q^(k*k+(r+1)*k) = q^(k*k+r*k)*q^k := by
    rw [← pow_add]
    congr 1
    ring
  simp only [c628Term]
  rw [c628W_step b q hq (m+k),hpow,hi,he]
  ring

-- Subtraction of adjacent lambda shifts removes (1-q^k) from (q;q)_k.
private theorem c628H_lshift (b l q : ℂ) (hq : ‖q‖ < 1) (m r : ℕ) :
    c628H b l q m r =
      c628H b l q m (r+1) + (l*q^(r+1))*c628H b l q (m+1) (r+2) := by
  have hs := c628_summable b l q hq m r
  have ht := c628_summable b l q hq m (r+1)
  have hdiff : c628H b l q m r - c628H b l q m (r+1) =
      (l*q^(r+1))*c628H b l q (m+1) (r+2) := by
    unfold c628H
    rw [← hs.tsum_sub ht, (hs.sub ht).tsum_eq_zero_add]
    have hz : c628Term b l q m r 0 - c628Term b l q m (r+1) 0 = 0 := by
      simp [c628Term]
    rw [hz,zero_add,← tsum_mul_left]
    apply tsum_congr
    intro k
    have hD : Upstream.finiteQPoch q q k ≠ 0 :=
      finiteEulerPochhammer_ne_zero q hq k
    have hf : 1-q*q^k ≠ 0 := eulerPochhammerFactor_ne_zero q hq k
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
    simp only [c628Term,hidx,hpow1,hpow2,pow_succ l,Upstream.finiteQPoch_succ]
    field_simp [hD,hf] <;> ring
  linear_combination hdiff

-- The extra numerator is now on the odd steps, including the first step.
private theorem c628H_odd_shift (b l q : ℂ) (hq : ‖q‖ < 1) (m r : ℕ) :
    c628H b l q m r = c628H b l q (m+1) (r+1) +
      (b*q^(m+1)+l*q^(r+1))*c628H b l q (m+1) (r+2) := by
  have h1 := c628H_bshift b l q hq m r
  have h2 := c628H_lshift b l q hq (m+1) r
  have h3 := c628H_lshift b l q hq (m+1) (r+1)
  have h4 := c628H_bshift b l q hq (m+1) (r+2)
  simp only [Nat.add_assoc] at h1 h2 h3 h4
  simp only [pow_add,pow_one] at h1 h2 h3 h4 ⊢
  linear_combination h1 + h2 + (b*(q^m*q))*h3 - (l*(q^r*q))*h4

private def c628u (b l q : ℂ) (n : ℕ) : ℂ :=
  if n%2=1 then b*q^((n+1)/2)+l*q^n else l*q^n

private def c628T (b l q : ℂ) (n : ℕ) : ℂ := c628H b l q ((n+1)/2) n

private theorem c628T_rec (b l q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    c628T b l q n = c628T b l q (n+1) +
      c628u b l q (n+1)*c628T b l q (n+2) := by
  by_cases he : n%2=0
  · obtain ⟨m,rfl⟩ : ∃ m : ℕ, n=2*m := ⟨n/2,by omega⟩
    have h0 : (2*m+1)/2=m := by omega
    have h1 : (2*m+1+1)/2=m+1 := by omega
    have h2 : (2*m+2+1)/2=m+1 := by omega
    have hu : c628u b l q (2*m+1) = b*q^(m+1)+l*q^(2*m+1) := by
      simp only [c628u,if_pos (show (2*m+1)%2=1 by omega),h1]
    unfold c628T
    rw [h0,h1,h2,hu]
    exact c628H_odd_shift b l q hq m (2*m)
  · obtain ⟨m,rfl⟩ : ∃ m : ℕ, n=2*m+1 := ⟨n/2,by omega⟩
    have h0 : (2*m+1+1)/2=m+1 := by omega
    have h1 : (2*m+1+1+1)/2=m+1 := by omega
    have h2 : (2*m+1+2+1)/2=m+2 := by omega
    have hu : c628u b l q (2*m+1+1) = l*q^(2*m+1+1) := by
      simp only [c628u,if_neg (show (2*m+1+1)%2≠1 by omega)]
    unfold c628T
    rw [h0,h1,h2,hu]
    exact c628H_lshift b l q hq (m+1) (2*m+1)

private theorem c628T_lim (b l q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (c628T b l q) atTop (𝓝 1) := by
  obtain ⟨K,hK0,hK⟩ := c628W_bound b q hq
  have hs : Summable (Entry_1_6_1.squareTerm l q) :=
    Entry_1_6_1.squareTerm_summable l q hq
  let g : ℕ → ℂ := fun k => if k=0 then 1 else 0
  have hg : HasSum g 1 := hasSum_ite_eq (0:ℕ) (1:ℂ)
  have hlim (k : ℕ) :
      Tendsto (fun n : ℕ => c628Term b l q ((n+1)/2) n k) atTop (𝓝 (g k)) := by
    have hidx : Tendsto (fun n : ℕ => (n+1)/2+k) atTop atTop :=
      tendsto_atTop_atTop.2 fun B => ⟨2*B,fun n hn => by omega⟩
    have hw : Tendsto (fun n : ℕ => c628W b q ((n+1)/2+k)) atTop (𝓝 1) :=
      (c628W_lim b q hq).comp hidx
    by_cases hk : k=0
    · subst k
      have heq : (fun n : ℕ => c628Term b l q ((n+1)/2) n 0) =
          (fun n : ℕ => c628W b q ((n+1)/2+0)) := by
        funext n
        simp [c628Term,Upstream.finiteQPoch_zero]
      rw [heq]
      change Tendsto (fun n : ℕ => c628W b q ((n+1)/2+0)) atTop (𝓝 1)
      exact hw
    · have hidx' : Tendsto (fun n : ℕ => k*k+n*k) atTop atTop := by
        refine tendsto_atTop_atTop.2 (fun B => ⟨B,fun n hn => ?_⟩)
        have hh := Nat.mul_le_mul_left n (show 1≤k by omega)
        rw [mul_one] at hh
        omega
      have hp : Tendsto (fun n : ℕ => q^(k*k+n*k)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp hidx'
      have h := (((tendsto_const_nhds (x:=l^k)).mul hp).mul hw).div_const
        (Upstream.finiteQPoch q q k)
      change Tendsto
        (fun n : ℕ => l^k*q^(k*k+n*k)*c628W b q ((n+1)/2+k) /
          Upstream.finiteQPoch q q k) atTop
        (𝓝 ((l^k*0)*1 / Upstream.finiteQPoch q q k)) at h
      simp only [g,if_neg hk]
      change Tendsto
        (fun n : ℕ => l^k*q^(k*k+n*k)*c628W b q ((n+1)/2+k) /
          Upstream.finiteQPoch q q k) atTop (𝓝 0)
      simpa only [mul_zero,zero_mul,zero_div] using h
  have hh := tendsto_tsum_of_dominated_convergence (hs.norm.mul_left K)
    hlim (Filter.Eventually.of_forall fun n k =>
      c628Term_bound b l q hq K hK0 hK ((n+1)/2) n k)
  rw [hg.tsum_eq] at hh
  change Tendsto (fun n : ℕ => ∑' k : ℕ, c628Term b l q ((n+1)/2) n k)
    atTop (𝓝 1)
  exact hh

-- Both families of partial numerators have a summable geometric majorant.
private theorem c628u_summable (b l q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ‖c628u b l q (n+1)‖) := by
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
    ((summable_geometric_of_lt_one hr0 hr).mul_left (‖b‖+‖l‖))
  intro n
  have h1 := mul_le_mul_of_nonneg_left (hp n (n+1) (by omega)) (norm_nonneg l)
  have h2 := mul_le_mul_of_nonneg_left (hp n ((n+1+1)/2) (by omega)) (norm_nonneg b)
  unfold c628u
  split_ifs
  · calc
      _ ≤ ‖b‖*‖q^((n+1+1)/2)‖+‖l‖*‖q^(n+1)‖ := by
        simpa only [norm_mul] using norm_add_le (b*q^((n+1+1)/2)) (l*q^(n+1))
      _ ≤ _ := by rw [add_mul]; exact add_le_add h2 h1
  · rw [norm_mul,add_mul]
    linarith [mul_nonneg (norm_nonneg b) (pow_nonneg hr0 n)]

private abbrev c628S (b l q : ℂ) (n : ℕ) :=
  ch6Continuants (c628u b l q) (fun _ => 1) n

private theorem c628S_step (b l q : ℂ) (n : ℕ) :
    c628S b l q (n+1) =
      (((c628S b l q n).1.2,
        (c628S b l q n).1.2+c628u b l q (n+1)*(c628S b l q n).1.1),
       ((c628S b l q n).2.2,
        (c628S b l q n).2.2+c628u b l q (n+1)*(c628S b l q n).2.1)) := by
  change ch6Continuants (c628u b l q) (fun _ => 1) (n+1) = _
  rw [ch6Continuants]
  simp only [one_mul]

private theorem c628_invariants (b l q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    ((c628S b l q n).1.2*c628T b l q (n+1) +
      (c628S b l q n).1.1*(c628u b l q (n+1)*c628T b l q (n+2)) =
        c628T b l q 0) ∧
    ((c628S b l q n).2.2*c628T b l q (n+1) +
      (c628S b l q n).2.1*(c628u b l q (n+1)*c628T b l q (n+2)) =
        c628T b l q 1) := by
  induction n with
  | zero =>
    constructor
    · simpa [c628S,ch6Continuants] using (c628T_rec b l q hq 0).symm
    · simp [c628S,ch6Continuants]
  | succ n ih =>
    rw [c628S_step]
    simp only [Prod.fst,Prod.snd]
    constructor
    · calc
        _ = (c628S b l q n).1.2*c628T b l q (n+1) +
              (c628S b l q n).1.1*(c628u b l q (n+1)*c628T b l q (n+2)) := by
                rw [c628T_rec b l q hq (n+1)]
                ring
        _ = _ := ih.1
    · calc
        _ = (c628S b l q n).2.2*c628T b l q (n+1) +
              (c628S b l q n).2.1*(c628u b l q (n+1)*c628T b l q (n+2)) := by
                rw [c628T_rec b l q hq (n+1)]
                ring
        _ = _ := ih.2

private def c628M (b l q : ℂ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, (1+‖c628u b l q (j+1)‖)

private theorem c628M_nonneg (b l q : ℂ) (n : ℕ) : 0≤c628M b l q n := by
  unfold c628M
  exact Finset.prod_nonneg fun j _ => by positivity

private theorem c628M_step (b l q : ℂ) (n : ℕ) :
    c628M b l q (n+1) = c628M b l q n*(1+‖c628u b l q (n+1)‖) := by
  simp only [c628M,Finset.prod_range_succ]

private theorem c628S_bound (b l q : ℂ) (n : ℕ) :
    ‖(c628S b l q n).1.1‖ ≤ c628M b l q n ∧
    ‖(c628S b l q n).1.2‖ ≤ c628M b l q n ∧
    ‖(c628S b l q n).2.1‖ ≤ c628M b l q n ∧
    ‖(c628S b l q n).2.2‖ ≤ c628M b l q n := by
  induction n with
  | zero => simp [c628S,ch6Continuants,c628M]
  | succ n ih =>
    have hm : c628M b l q n ≤ c628M b l q (n+1) := by
      rw [c628M_step]
      nlinarith [mul_nonneg (c628M_nonneg b l q n) (norm_nonneg (c628u b l q (n+1)))]
    have hadd (x y : ℂ) (hx : ‖x‖ ≤ c628M b l q n) (hy : ‖y‖ ≤ c628M b l q n) :
        ‖x+c628u b l q (n+1)*y‖ ≤ c628M b l q (n+1) := by
      calc
        _ ≤ ‖x‖+‖c628u b l q (n+1)‖*‖y‖ := by
          simpa only [norm_mul] using norm_add_le x (c628u b l q (n+1)*y)
        _ ≤ c628M b l q n+‖c628u b l q (n+1)‖*c628M b l q n :=
          add_le_add hx (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
        _ = _ := by rw [c628M_step]; ring
    rw [c628S_step]
    exact ⟨ih.2.1.trans hm,hadd _ _ ih.2.1 ih.1,ih.2.2.2.trans hm,
      hadd _ _ ih.2.2.2 ih.2.2.1⟩

private theorem c628M_bound (b l q : ℂ) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0≤C ∧ ∀ n, c628M b l q n ≤ C := by
  have hs : Summable (fun n : ℕ => ‖(‖c628u b l q (n+1)‖ : ℝ)‖) := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] using c628u_summable b l q hq
  have hm : Tendsto (c628M b l q) atTop
      (𝓝 (∏' j : ℕ, (1+‖c628u b l q (j+1)‖))) :=
    (multipliable_one_add_of_summable hs).tendsto_prod_tprod_nat
  obtain ⟨C,hC⟩ := (Metric.isBounded_range_of_tendsto (c628M b l q) hm).exists_norm_le
  have hh (n : ℕ) : c628M b l q n ≤ C := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (c628M_nonneg b l q n)] using hC _ ⟨n,rfl⟩
  exact ⟨C,(c628M_nonneg b l q 0).trans (hh 0),hh⟩

private theorem c628_extract (b l q : ℂ) (hq : ‖q‖ < 1)
    (a p : ℕ → ℂ) (z : ℂ) (C : ℝ) (hC0 : 0≤C) (hC : ∀ n, ‖p n‖≤C)
    (hinv : ∀ n, a n*c628T b l q (n+1) +
      p n*(c628u b l q (n+1)*c628T b l q (n+2))=z) :
    Tendsto a atTop (𝓝 z) := by
  have ht := c628T_lim b l q hq
  obtain ⟨K,hK⟩ := (Metric.isBounded_range_of_tendsto (c628T b l q) ht).exists_norm_le
  have hK0 : 0≤K := (norm_nonneg _).trans (hK _ ⟨0,rfl⟩)
  have hK' (n : ℕ) : ‖c628T b l q n‖≤K := hK _ ⟨n,rfl⟩
  have hu := (c628u_summable b l q hq).tendsto_atTop_zero
  have herr : Tendsto (fun n : ℕ => p n*(c628u b l q (n+1)*c628T b l q (n+2))) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero,norm_mul]
    have hbound : Tendsto (fun n : ℕ => (C*K)*‖c628u b l q (n+1)‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using hu.const_mul (C*K)
    apply squeeze_zero' (Filter.Eventually.of_forall fun _ => by positivity) ?_ hbound
    apply Filter.Eventually.of_forall
    intro n
    calc
      _ ≤ C*(‖c628u b l q (n+1)‖*K) :=
        mul_le_mul (hC n) (mul_le_mul_of_nonneg_left (hK' (n+2)) (norm_nonneg _))
          (by positivity) hC0
      _ = _ := by ring
  have hprod : Tendsto (fun n : ℕ => a n*c628T b l q (n+1)) atTop (𝓝 z) := by
    have h := (tendsto_const_nhds (x:=z)).sub herr
    rw [sub_zero] at h
    apply h.congr
    intro n
    change z - p n*(c628u b l q (n+1)*c628T b l q (n+2)) =
      a n*c628T b l q (n+1)
    linear_combination -(hinv n)
  have ht1 : Tendsto (fun n : ℕ => c628T b l q (n+1)) atTop (𝓝 1) :=
    ht.comp (tendsto_atTop_atTop.2 fun N => ⟨N,fun n hn => by omega⟩)
  have hd := hprod.div ht1 (one_ne_zero : (1:ℂ)≠0)
  rw [div_one] at hd
  refine Filter.Tendsto.congr' ?_ hd
  filter_upwards [ht1.eventually_ne (one_ne_zero : (1:ℂ)≠0)] with n hn
  change a n*c628T b l q (n+1)/c628T b l q (n+1)=a n
  field_simp [hn]

private theorem c628_disk (q : ℂ) (hq : ‖q‖ < 1) (a : ℕ) (ha : a ≠ 0) :
    ‖q^a‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq ha

private theorem c628_u_eq (q : ℂ) :
    c628u q⁻¹ 1 (q^2) =
      (fun n : ℕ => if n%2=1 then q^n+q^(2*n) else q^(2*n)) := by
  funext n
  by_cases ho : n%2=1
  · have he : 2*((n+1)/2)=n+1 := by omega
    have hf : q⁻¹*(q^2)^((n+1)/2) = q^n := by
      by_cases hz : q=0
      · subst q
        have hn : n≠0 := by omega
        simp [zero_pow hn]
      · rw [← pow_mul q 2 ((n+1)/2),he,pow_succ' q n,
          ← mul_assoc,inv_mul_cancel₀ hz,one_mul]
    simp only [c628u,if_pos ho,one_mul,hf,← pow_mul q 2 n]
  · simp only [c628u,if_neg ho,one_mul,← pow_mul q 2 n]

-- The cleared series transformation from Part II, Entry 1.6.1.
-- Unlike the quotient formulation, this version requires only the base disk.
private theorem c628H_eval (b l q : ℂ) (hq : ‖q‖ < 1) (m r : ℕ) :
    c628H b l q m r =
      Entry_1_6_1.correctedRightSeries (-b*q^m) (l*q^r) q := by
  have h := Entry_1_6_1.correctedIdentity (-b*q^m) (l*q^r) q hq
  change Entry_1_6_1.extendedLeftSeries (-b*q^m) (l*q^r) q =
    Entry_1_6_1.correctedRightSeries (-b*q^m) (l*q^r) q at h
  rw [← h]
  unfold c628H Entry_1_6_1.extendedLeftSeries
  apply tsum_congr
  intro k
  have hp : ((-b*q^m)*q)*q^k = (-b*q)*q^(m+k) := by
    rw [pow_add q m k]
    ring
  unfold c628Term c628W Entry_1_6_1.extendedLeftTerm
  rw [hp,mul_pow l (q^r) k,← pow_mul q r k,
    pow_add q (k*k) (r*k),show k^2=k*k by ring]
  ring

-- The two homogeneous endpoint coefficients are already evaluated in the
-- pinned Gollnitz--Gordon modules. Match them before summing.
private theorem c628_right0 (q : ℂ) (hq0 : q≠0) (k : ℕ) :
    Entry_1_6_1.correctedRightTerm (-q⁻¹) 1 (q^2) k =
      Entry_1_7_11.leftTerm (-q) k := by
  have ha : -q⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hq0)
  have hparam : (1:ℂ)/(-q⁻¹) = -q := by simp [div_eq_mul_inv]
  have hbase : (-q)^(2:ℕ)=q^(2:ℕ) := by ring
  have harg : -(-q)⁻¹=q⁻¹ := by simp
  have hsign : (-1:ℂ)^k*(-q⁻¹)^k = (q⁻¹)^k := by
    rw [← mul_pow]
    simp
  rw [← Entry_1_6_1.literalRightTerm_eq_corrected (-q⁻¹) 1 (q^2) k ha]
  calc
    _ = Upstream.finiteQPoch (-q) (q^2) k *
        Entry_1_7_11.endpointCoefficient (-q) k := by
      unfold Entry_1_6_1.literalRightTerm Entry_1_7_11.endpointCoefficient
        Entry_1_4_6.eulerParameterTerm
      rw [hparam,hbase,harg,← hsign]
      ring
    _ = _ := by
      rw [Entry_1_7_11.endpointCoefficient_eq_source (-q) (neg_ne_zero.mpr hq0) k]
      unfold Entry_1_7_11.leftTerm
      rw [hbase]
      ring

private theorem c628_right1 (q : ℂ) (hq0 : q≠0) (k : ℕ) :
    Entry_1_6_1.correctedRightTerm (-q) (q^2) (q^2) k =
      Entry_1_7_12.leftTerm (-q) k := by
  have ha : -q ≠ 0 := neg_ne_zero.mpr hq0
  have hparam : q^2/(-q) = -q := by field_simp [hq0] <;> ring
  have hbase : (-q)^(2:ℕ)=q^(2:ℕ) := by ring
  have hsign : (-1:ℂ)^k*(-q)^k = q^k := by
    rw [← mul_pow]
    simp
  rw [← Entry_1_6_1.literalRightTerm_eq_corrected (-q) (q^2) (q^2) k ha]
  calc
    _ = Upstream.finiteQPoch (-q) (q^2) k *
        Entry_1_7_12.endpointCoefficient (-q) k := by
      unfold Entry_1_6_1.literalRightTerm Entry_1_7_12.endpointCoefficient
        Entry_1_4_6.eulerParameterTerm
      rw [hparam,hbase,neg_neg,← hsign]
      ring
    _ = _ := by
      rw [Entry_1_7_12.endpointCoefficient_eq_source (-q) k]
      unfold Entry_1_7_12.leftTerm
      rw [hbase]
      ring

private theorem c628_H_zero (m r : ℕ) : c628H 0 1 0 m r = 1 := by
  unfold c628H
  rw [tsum_eq_single 0]
  · simp [c628Term,c628W,qPochhammerInfinity,qPochhammerFactor,
      Upstream.finiteQPoch_zero]
  · intro k hk
    have hkk : 0 < k*k := Nat.mul_pos (Nat.pos_of_ne_zero hk) (Nat.pos_of_ne_zero hk)
    have he : k*k+r*k ≠ 0 := by omega
    simp [c628Term,zero_pow he]

private theorem c628_initial (q : ℂ) (hq : ‖q‖ < 1) :
    c628T q⁻¹ 1 (q^2) 0 = Entry_1_7_11.leftSeries (-q) ∧
    c628T q⁻¹ 1 (q^2) 1 = Entry_1_7_12.leftSeries (-q) := by
  by_cases hq0 : q=0
  · subst q
    constructor
    · simpa only [c628T,inv_zero,neg_zero,zero_pow (by decide : (2:ℕ)≠0),
        Entry_1_7_11.leftSeries_zero] using c628_H_zero 0 0
    · simpa only [c628T,inv_zero,neg_zero,zero_pow (by decide : (2:ℕ)≠0),
        Entry_1_7_12.leftSeries_zero] using c628_H_zero 1 1
  · have hq2 := c628_disk q hq 2 (by decide)
    have h0 := c628H_eval q⁻¹ 1 (q^2) hq2 0 0
    have h1 := c628H_eval q⁻¹ 1 (q^2) hq2 1 1
    simp only [pow_zero,mul_one] at h0
    simp only [pow_one,one_mul] at h1
    have harg : -(q⁻¹)*q^2 = -q := by field_simp [hq0] <;> ring
    rw [harg] at h1
    constructor
    · change c628H q⁻¹ 1 (q^2) 0 0 = _
      rw [h0]
      unfold Entry_1_6_1.correctedRightSeries Entry_1_7_11.leftSeries
      exact tsum_congr (c628_right0 q hq0)
    · change c628H q⁻¹ 1 (q^2) 1 1 = _
      rw [h1]
      unfold Entry_1_6_1.correctedRightSeries Entry_1_7_12.leftSeries
      exact tsum_congr (c628_right1 q hq0)

private theorem c628_values (q : ℂ) (hq : ‖q‖ < 1) :
    c628T q⁻¹ 1 (q^2) 0 ≠ 0 ∧
    c628T q⁻¹ 1 (q^2) 1 / c628T q⁻¹ 1 (q^2) 0 =
      qPochInf q (q^8)*qPochInf (q^7) (q^8) /
        (qPochInf (q^3) (q^8)*qPochInf (q^5) (q^8)) := by
  obtain ⟨h0,h1⟩ := c628_initial q hq
  by_cases hq0 : q=0
  · subst q
    rw [neg_zero,Entry_1_7_11.leftSeries_zero] at h0
    rw [neg_zero,Entry_1_7_12.leftSeries_zero] at h1
    rw [h0,h1]
    simp [qPochInf]
  · have hnq : ‖-q‖ < 1 := by simpa only [norm_neg] using hq
    have hnq0 : -q ≠ 0 := neg_ne_zero.mpr hq0
    have e0 := Entry_1_7_11.identity (-q) hnq
    have e1 := Entry_1_7_12.identity (-q) hnq
    change Entry_1_7_11.leftSeries (-q) =
      Entry_1_6_6.psi ((-q)^4)/ramanujanTheta (-q) ((-q)^7) at e0
    change Entry_1_7_12.leftSeries (-q) =
      Entry_1_6_6.psi ((-q)^4)/ramanujanTheta ((-q)^3) ((-q)^5) at e1
    rw [e0] at h0
    rw [e1] at h1
    have h17 := Entry_1_7_11.theta17_ne_zero (-q) hnq
    have h35 := Entry_1_7_12.theta35_ne_zero (-q) hnq
    have h4 := c628_disk (-q) hnq 4 (by decide)
    have hpsi : Entry_1_6_6.psi ((-q)^4) ≠ 0 := by
      rw [Entry_1_6_6.psi_eq_gaussProduct ((-q)^4) h4]
      exact mul_ne_zero
        (eulerPochhammerInfinity_ne_zero _ (c628_disk _ h4 2 (by decide)))
        (qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
          (by simpa only [norm_neg] using h4) h4)
    constructor
    · rw [h0]
      exact div_ne_zero hpsi h17
    · rw [h0,h1]
      calc
        _ = ramanujanTheta (-q) ((-q)^7) /
            ramanujanTheta ((-q)^3) ((-q)^5) := by
          apply (div_eq_div_iff (div_ne_zero hpsi h17) h35).2
          calc
            _ = Entry_1_6_6.psi ((-q)^4) := div_mul_cancel₀ _ h35
            _ = _ := by rw [mul_comm,div_mul_cancel₀ _ h17]
        _ = _ := by
          have ht17 := Entry_1_7_11.theta17_eq_product (-q) hnq hnq0
          have ht35 := Entry_1_7_11.theta35_eq_product (-q) hnq hnq0
          have h8 : (-q)^(8:ℕ) = q^(8:ℕ) := by ring
          have h7' : -((-q)^(7:ℕ)) = q^(7:ℕ) := by ring
          have h3' : -((-q)^(3:ℕ)) = q^(3:ℕ) := by ring
          have h5' : -((-q)^(5:ℕ)) = q^(5:ℕ) := by ring
          rw [neg_neg,h7',h8] at ht17
          rw [h3',h5',h8] at ht35
          rw [ht17,ht35]
          change (qPochhammerInfinity q (q^8)*qPochhammerInfinity (q^7) (q^8)*
              qPochhammerInfinity (q^8) (q^8)) /
            (qPochhammerInfinity (q^3) (q^8)*qPochhammerInfinity (q^5) (q^8)*
              qPochhammerInfinity (q^8) (q^8)) =
            (qPochhammerInfinity q (q^8)*qPochhammerInfinity (q^7) (q^8)) /
            (qPochhammerInfinity (q^3) (q^8)*qPochhammerInfinity (q^5) (q^8))
          have hq8 := c628_disk q hq 8 (by decide)
          have hD : qPochhammerInfinity (q^3) (q^8)*
              qPochhammerInfinity (q^5) (q^8) ≠ 0 :=
            mul_ne_zero
              (qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
                (c628_disk q hq 3 (by decide)) hq8)
              (qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
                (c628_disk q hq 5 (by decide)) hq8)
          have hE := eulerPochhammerInfinity_ne_zero (q^8) hq8
          apply (div_eq_div_iff (mul_ne_zero hD hE) hD).2
          ring

end

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes RNotes.PartII.Chapter01
open Filter
open scoped BigOperators Topology
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    ch6HasCF true 1 ((fun n => if n % 2 = 1 then q ^ n + q ^ (2 * n) else q ^ (2 * n))) (fun _ => 1)
      (qPochInf q (q ^ 8) * qPochInf (q ^ 7) (q ^ 8) / (qPochInf (q ^ 3) (q ^ 8) * qPochInf (q ^ 5) (q ^ 8))) := by
  have hq2 := c628_disk q hq 2 (by decide)
  obtain ⟨hne,hratio⟩ := c628_values q hq
  obtain ⟨C,hC0,hC⟩ := c628M_bound q⁻¹ 1 (q^2) hq2
  have ha : Tendsto (fun n : ℕ => (c628S q⁻¹ 1 (q^2) n).1.2)
      atTop (𝓝 (c628T q⁻¹ 1 (q^2) 0)) :=
    c628_extract q⁻¹ 1 (q^2) hq2
      (fun n => (c628S q⁻¹ 1 (q^2) n).1.2) (fun n => (c628S q⁻¹ 1 (q^2) n).1.1)
      (c628T q⁻¹ 1 (q^2) 0) C hC0
      (fun n => (c628S_bound q⁻¹ 1 (q^2) n).1.trans (hC n))
      (fun n => (c628_invariants q⁻¹ 1 (q^2) hq2 n).1)
  have hb : Tendsto (fun n : ℕ => (c628S q⁻¹ 1 (q^2) n).2.2)
      atTop (𝓝 (c628T q⁻¹ 1 (q^2) 1)) :=
    c628_extract q⁻¹ 1 (q^2) hq2
      (fun n => (c628S q⁻¹ 1 (q^2) n).2.2) (fun n => (c628S q⁻¹ 1 (q^2) n).2.1)
      (c628T q⁻¹ 1 (q^2) 1) C hC0
      (fun n => (c628S_bound q⁻¹ 1 (q^2) n).2.2.1.trans (hC n))
      (fun n => (c628_invariants q⁻¹ 1 (q^2) hq2 n).2)
  have hlim := hb.div ha hne
  rw [hratio] at hlim
  rw [← c628_u_eq q]
  unfold ch6HasCF
  simp only [if_true,one_mul]
  exact ⟨ha.eventually_ne hne,hlim⟩
