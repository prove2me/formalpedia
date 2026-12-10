-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.corollary_6_2_5
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:33:14.893192+00:00
-- url     : https://prove2.me/submissions/9e5e20b4-01ee-453d-97b4-f52539987cc9

import Definitions.hex_fa.hex_45.Def_RamanujanLostNotebook_PartI_ch06_ch6Continuants
import Definitions.hex_fc.hex_55.Def_RamanujanLostNotebook_PartI_ch06_ch6HasCF
import Definitions.hex_40.hex_f5.Def_RamanujanLostNotebook_PartI_ch06_ch6MainNum
import Definitions.hex_60.hex_db.Def_RamanujanLostNotebook_PartI_ch06_ch6RegularCF
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial
import Definitions.hex_a6.hex_03.Def_RNotes_PartII_Chapter01_Entry_1_6_1
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.corollary_6_2_5`

Title: Special continued fraction 5.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Corollary 6.2.5, p. 152, eq. (6.2.29).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

open RNotes RNotes.PartII.Chapter01
open Filter
open scoped BigOperators Topology

noncomputable section

private def c625W (b q : ℂ) (m : ℕ) : ℂ :=
  qPochhammerInfinity ((-b*q)*q^m) q

private theorem c625W_step (b q : ℂ) (hq : ‖q‖ < 1) (m : ℕ) :
    c625W b q m = (1+b*q^(m+1))*c625W b q (m+1) := by
  have h := qPochhammerInfinity_one_step ((-b*q)*q^m) q hq
  have hf : 1-(-b*q)*q^m = 1+b*q^(m+1) := by
    rw [pow_succ] <;> ring
  have ha : ((-b*q)*q^m)*q = (-b*q)*q^(m+1) := by
    rw [pow_succ] <;> ring
  rw [hf,ha] at h
  unfold c625W
  exact h

private theorem c625W_lim (b q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (c625W b q) atTop (𝓝 1) :=
  tendsto_qPochhammerInfinity_parameter_qpow (-b*q) q hq

private def c625Term (b l q : ℂ) (m r k : ℕ) : ℂ :=
  l^k * q^(k*k+r*k) * c625W b q (m+k) / Upstream.finiteQPoch q q k

private def c625H (b l q : ℂ) (m r : ℕ) : ℂ :=
  ∑' k : ℕ, c625Term b l q m r k

private theorem c625Term_factor (b l q : ℂ) (m r k : ℕ) :
    c625Term b l q m r k =
      Entry_1_6_1.squareTerm l q k * q^(r*k) * c625W b q (m+k) := by
  unfold c625Term Entry_1_6_1.squareTerm
  rw [show k^2=k*k by ring, pow_add q (k*k) (r*k)]
  ring

private theorem c625W_bound (b q : ℂ) (hq : ‖q‖ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m : ℕ, ‖c625W b q m‖ ≤ K := by
  obtain ⟨K,hK⟩ := (Metric.isBounded_range_of_tendsto
    (c625W b q) (c625W_lim b q hq)).exists_norm_le
  exact ⟨K,(norm_nonneg _).trans (hK _ ⟨0,rfl⟩),
    fun m => hK _ ⟨m,rfl⟩⟩

private theorem c625Term_bound (b l q : ℂ) (hq : ‖q‖ < 1)
    (K : ℝ) (hK0 : 0 ≤ K) (hK : ∀ m, ‖c625W b q m‖ ≤ K)
    (m r k : ℕ) :
    ‖c625Term b l q m r k‖ ≤ K * ‖Entry_1_6_1.squareTerm l q k‖ := by
  have hp : ‖q^(r*k)‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg q) hq.le
  rw [c625Term_factor,norm_mul,norm_mul]
  calc
    _ ≤ (‖Entry_1_6_1.squareTerm l q k‖ * 1) * K :=
      mul_le_mul (mul_le_mul_of_nonneg_left hp (norm_nonneg _))
        (hK (m+k)) (norm_nonneg _) (by positivity)
    _ = _ := by ring

private theorem c625_summable (b l q : ℂ) (hq : ‖q‖ < 1) (m r : ℕ) :
    Summable (c625Term b l q m r) := by
  obtain ⟨K,hK0,hK⟩ := c625W_bound b q hq
  have hs : Summable (Entry_1_6_1.squareTerm l q) :=
    Entry_1_6_1.squareTerm_summable l q hq
  exact Summable.of_norm_bounded (hs.norm.mul_left K)
    (c625Term_bound b l q hq K hK0 hK m r)

-- Removing the first factor of the infinite product shifts m.
private theorem c625H_bshift (b l q : ℂ) (hq : ‖q‖ < 1) (m r : ℕ) :
    c625H b l q m r =
      c625H b l q (m+1) r + (b*q^(m+1))*c625H b l q (m+1) (r+1) := by
  unfold c625H
  rw [← tsum_mul_left, ← (c625_summable b l q hq (m+1) r).tsum_add
    ((c625_summable b l q hq (m+1) (r+1)).mul_left (b*q^(m+1)))]
  apply tsum_congr
  intro k
  have hi : m+k+1 = m+1+k := by omega
  have hpow : q^(m+k+1) = q^(m+1)*q^k := by
    rw [← pow_add,hi]
  have he : q^(k*k+(r+1)*k) = q^(k*k+r*k)*q^k := by
    rw [← pow_add]
    congr 1
    ring
  simp only [c625Term]
  rw [c625W_step b q hq (m+k),hpow,hi,he]
  ring

-- Subtraction of adjacent lambda shifts removes (1-q^k) from (q;q)_k.
private theorem c625H_lshift (b l q : ℂ) (hq : ‖q‖ < 1) (m r : ℕ) :
    c625H b l q m r =
      c625H b l q m (r+1) + (l*q^(r+1))*c625H b l q (m+1) (r+2) := by
  have hs := c625_summable b l q hq m r
  have ht := c625_summable b l q hq m (r+1)
  have hdiff : c625H b l q m r - c625H b l q m (r+1) =
      (l*q^(r+1))*c625H b l q (m+1) (r+2) := by
    unfold c625H
    rw [← hs.tsum_sub ht, (hs.sub ht).tsum_eq_zero_add]
    have hz : c625Term b l q m r 0 - c625Term b l q m (r+1) 0 = 0 := by
      simp [c625Term]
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
    simp only [c625Term,hidx,hpow1,hpow2,pow_succ l,Upstream.finiteQPoch_succ]
    field_simp [hD,hf] <;> ring
  linear_combination hdiff

private theorem c625H_even_shift (b l q : ℂ) (hq : ‖q‖ < 1) (m r : ℕ) :
    c625H b l q m (r+1) = c625H b l q (m+1) (r+2) +
      (b*q^(m+1)+l*q^(r+2))*c625H b l q (m+1) (r+3) := by
  have h1 := c625H_bshift b l q hq m (r+1)
  have h2 := c625H_lshift b l q hq (m+1) (r+1)
  have h3 := c625H_lshift b l q hq (m+1) (r+2)
  have h4 := c625H_bshift b l q hq (m+1) (r+3)
  simp only [Nat.add_assoc] at h1 h2 h3 h4
  simp only [pow_add,pow_one] at h1 h2 h3 h4 ⊢
  linear_combination h1 + h2 + (b*(q^m*q))*h3 - (l*(q^r*q^2))*h4

private abbrev c625u (b l q : ℂ) := ch6MainNum 0 b l q

private def c625T (b l q : ℂ) (n : ℕ) : ℂ := c625H b l q (n/2) n

private theorem c625T_rec (b l q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    c625T b l q n = c625T b l q (n+1) +
      c625u b l q (n+1)*c625T b l q (n+2) := by
  by_cases he : n%2=0
  · obtain ⟨m,rfl⟩ : ∃ m : ℕ, n=2*m := ⟨n/2,by omega⟩
    have h0 : (2*m)/2=m := by omega
    have h1 : (2*m+1)/2=m := by omega
    have h2 : (2*m+2)/2=m+1 := by omega
    have hu : c625u b l q (2*m+1) = l*q^(2*m+1) := by
      simp [c625u,ch6MainNum,show (2*m+1)%2=1 by omega]
    simpa only [c625T,h0,h1,h2,hu] using c625H_lshift b l q hq m (2*m)
  · obtain ⟨m,rfl⟩ : ∃ m : ℕ, n=2*m+1 := ⟨n/2,by omega⟩
    have h1 : (2*m+1)/2=m := by omega
    have h2 : (2*m+2)/2=m+1 := by omega
    have h3 : (2*m+3)/2=m+1 := by omega
    have hu : c625u b l q (2*m+2) = b*q^(m+1)+l*q^(2*m+2) := by
      simp [c625u,ch6MainNum,show (2*m+2)%2=0 by omega,h2]
    simpa only [c625T,h1,h2,h3,hu] using c625H_even_shift b l q hq m (2*m)

private theorem c625T_lim (b l q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (c625T b l q) atTop (𝓝 1) := by
  obtain ⟨K,hK0,hK⟩ := c625W_bound b q hq
  have hs : Summable (Entry_1_6_1.squareTerm l q) :=
    Entry_1_6_1.squareTerm_summable l q hq
  let g : ℕ → ℂ := fun k => if k=0 then 1 else 0
  have hg : HasSum g 1 := hasSum_ite_eq (0:ℕ) (1:ℂ)
  have hlim (k : ℕ) :
      Tendsto (fun n : ℕ => c625Term b l q (n/2) n k) atTop (𝓝 (g k)) := by
    have hidx : Tendsto (fun n : ℕ => n/2+k) atTop atTop :=
      tendsto_atTop_atTop.2 fun B => ⟨2*B,fun n hn => by omega⟩
    have hw : Tendsto (fun n : ℕ => c625W b q (n/2+k)) atTop (𝓝 1) :=
      (c625W_lim b q hq).comp hidx
    by_cases hk : k=0
    · subst k
      have heq : (fun n : ℕ => c625Term b l q (n/2) n 0) =
          (fun n : ℕ => c625W b q (n/2+0)) := by
        funext n
        simp [c625Term,Upstream.finiteQPoch_zero]
      rw [heq]
      change Tendsto (fun n : ℕ => c625W b q (n/2+0)) atTop (𝓝 1)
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
        (fun n : ℕ => l^k*q^(k*k+n*k)*c625W b q (n/2+k) /
          Upstream.finiteQPoch q q k) atTop
        (𝓝 ((l^k*0)*1 / Upstream.finiteQPoch q q k)) at h
      simp only [g,if_neg hk]
      change Tendsto
        (fun n : ℕ => l^k*q^(k*k+n*k)*c625W b q (n/2+k) /
          Upstream.finiteQPoch q q k) atTop (𝓝 0)
      simpa only [mul_zero,zero_mul,zero_div] using h
  have hh := tendsto_tsum_of_dominated_convergence (hs.norm.mul_left K)
    hlim (Filter.Eventually.of_forall fun n k =>
      c625Term_bound b l q hq K hK0 hK (n/2) n k)
  rw [hg.tsum_eq] at hh
  change Tendsto (fun n : ℕ => ∑' k : ℕ, c625Term b l q (n/2) n k)
    atTop (𝓝 1)
  exact hh

-- Both families of partial numerators have a summable geometric majorant.
private theorem c625u_summable (b l q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ‖c625u b l q (n+1)‖) := by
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
  have h2 := mul_le_mul_of_nonneg_left (hp n ((n+1)/2) (by omega)) (norm_nonneg b)
  change ‖ch6MainNum 0 b l q (n+1)‖ ≤ (‖b‖+‖l‖)*r^n
  unfold ch6MainNum
  split_ifs
  · simp only [zero_mul,zero_add,norm_mul]
    rw [add_mul]
    linarith [mul_nonneg (norm_nonneg b) (pow_nonneg hr0 n)]
  · calc
      _ ≤ ‖b‖*‖q^((n+1)/2)‖+‖l‖*‖q^(n+1)‖ := by
        simpa only [norm_mul] using norm_add_le (b*q^((n+1)/2)) (l*q^(n+1))
      _ ≤ _ := by rw [add_mul]; exact add_le_add h2 h1

private abbrev c625S (b l q : ℂ) (n : ℕ) :=
  ch6Continuants (c625u b l q) (fun _ => 1) n

private theorem c625S_step (b l q : ℂ) (n : ℕ) :
    c625S b l q (n+1) =
      (((c625S b l q n).1.2,
        (c625S b l q n).1.2+c625u b l q (n+1)*(c625S b l q n).1.1),
       ((c625S b l q n).2.2,
        (c625S b l q n).2.2+c625u b l q (n+1)*(c625S b l q n).2.1)) := by
  change ch6Continuants (c625u b l q) (fun _ => 1) (n+1) = _
  rw [ch6Continuants]
  simp only [one_mul]

private theorem c625_invariants (b l q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    ((c625S b l q n).1.2*c625T b l q (n+1) +
      (c625S b l q n).1.1*(c625u b l q (n+1)*c625T b l q (n+2)) =
        c625T b l q 0) ∧
    ((c625S b l q n).2.2*c625T b l q (n+1) +
      (c625S b l q n).2.1*(c625u b l q (n+1)*c625T b l q (n+2)) =
        c625T b l q 1) := by
  induction n with
  | zero =>
    constructor
    · simpa [c625S,ch6Continuants] using (c625T_rec b l q hq 0).symm
    · simp [c625S,ch6Continuants]
  | succ n ih =>
    rw [c625S_step]
    simp only [Prod.fst,Prod.snd]
    constructor
    · calc
        _ = (c625S b l q n).1.2*c625T b l q (n+1) +
              (c625S b l q n).1.1*(c625u b l q (n+1)*c625T b l q (n+2)) := by
                rw [c625T_rec b l q hq (n+1)]
                ring
        _ = _ := ih.1
    · calc
        _ = (c625S b l q n).2.2*c625T b l q (n+1) +
              (c625S b l q n).2.1*(c625u b l q (n+1)*c625T b l q (n+2)) := by
                rw [c625T_rec b l q hq (n+1)]
                ring
        _ = _ := ih.2

private def c625M (b l q : ℂ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, (1+‖c625u b l q (j+1)‖)

private theorem c625M_nonneg (b l q : ℂ) (n : ℕ) : 0≤c625M b l q n := by
  unfold c625M
  exact Finset.prod_nonneg fun j _ => by positivity

private theorem c625M_step (b l q : ℂ) (n : ℕ) :
    c625M b l q (n+1) = c625M b l q n*(1+‖c625u b l q (n+1)‖) := by
  simp only [c625M,Finset.prod_range_succ]

private theorem c625S_bound (b l q : ℂ) (n : ℕ) :
    ‖(c625S b l q n).1.1‖ ≤ c625M b l q n ∧
    ‖(c625S b l q n).1.2‖ ≤ c625M b l q n ∧
    ‖(c625S b l q n).2.1‖ ≤ c625M b l q n ∧
    ‖(c625S b l q n).2.2‖ ≤ c625M b l q n := by
  induction n with
  | zero => simp [c625S,ch6Continuants,c625M]
  | succ n ih =>
    have hm : c625M b l q n ≤ c625M b l q (n+1) := by
      rw [c625M_step]
      nlinarith [mul_nonneg (c625M_nonneg b l q n) (norm_nonneg (c625u b l q (n+1)))]
    have hadd (x y : ℂ) (hx : ‖x‖ ≤ c625M b l q n) (hy : ‖y‖ ≤ c625M b l q n) :
        ‖x+c625u b l q (n+1)*y‖ ≤ c625M b l q (n+1) := by
      calc
        _ ≤ ‖x‖+‖c625u b l q (n+1)‖*‖y‖ := by
          simpa only [norm_mul] using norm_add_le x (c625u b l q (n+1)*y)
        _ ≤ c625M b l q n+‖c625u b l q (n+1)‖*c625M b l q n :=
          add_le_add hx (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
        _ = _ := by rw [c625M_step]; ring
    rw [c625S_step]
    exact ⟨ih.2.1.trans hm,hadd _ _ ih.2.1 ih.1,ih.2.2.2.trans hm,
      hadd _ _ ih.2.2.2 ih.2.2.1⟩

private theorem c625M_bound (b l q : ℂ) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0≤C ∧ ∀ n, c625M b l q n ≤ C := by
  have hs : Summable (fun n : ℕ => ‖(‖c625u b l q (n+1)‖ : ℝ)‖) := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] using c625u_summable b l q hq
  have hm : Tendsto (c625M b l q) atTop
      (𝓝 (∏' j : ℕ, (1+‖c625u b l q (j+1)‖))) :=
    (multipliable_one_add_of_summable hs).tendsto_prod_tprod_nat
  obtain ⟨C,hC⟩ := (Metric.isBounded_range_of_tendsto (c625M b l q) hm).exists_norm_le
  have hh (n : ℕ) : c625M b l q n ≤ C := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (c625M_nonneg b l q n)] using hC _ ⟨n,rfl⟩
  exact ⟨C,(c625M_nonneg b l q 0).trans (hh 0),hh⟩

private theorem c625_extract (b l q : ℂ) (hq : ‖q‖ < 1)
    (a p : ℕ → ℂ) (z : ℂ) (C : ℝ) (hC0 : 0≤C) (hC : ∀ n, ‖p n‖≤C)
    (hinv : ∀ n, a n*c625T b l q (n+1) +
      p n*(c625u b l q (n+1)*c625T b l q (n+2))=z) :
    Tendsto a atTop (𝓝 z) := by
  have ht := c625T_lim b l q hq
  obtain ⟨K,hK⟩ := (Metric.isBounded_range_of_tendsto (c625T b l q) ht).exists_norm_le
  have hK0 : 0≤K := (norm_nonneg _).trans (hK _ ⟨0,rfl⟩)
  have hK' (n : ℕ) : ‖c625T b l q n‖≤K := hK _ ⟨n,rfl⟩
  have hu := (c625u_summable b l q hq).tendsto_atTop_zero
  have herr : Tendsto (fun n : ℕ => p n*(c625u b l q (n+1)*c625T b l q (n+2))) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero,norm_mul]
    have hbound : Tendsto (fun n : ℕ => (C*K)*‖c625u b l q (n+1)‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using hu.const_mul (C*K)
    apply squeeze_zero' (Filter.Eventually.of_forall fun _ => by positivity) ?_ hbound
    apply Filter.Eventually.of_forall
    intro n
    calc
      _ ≤ C*(‖c625u b l q (n+1)‖*K) :=
        mul_le_mul (hC n) (mul_le_mul_of_nonneg_left (hK' (n+2)) (norm_nonneg _))
          (by positivity) hC0
      _ = _ := by ring
  have hprod : Tendsto (fun n : ℕ => a n*c625T b l q (n+1)) atTop (𝓝 z) := by
    have h := (tendsto_const_nhds (x:=z)).sub herr
    rw [sub_zero] at h
    apply h.congr
    intro n
    change z - p n*(c625u b l q (n+1)*c625T b l q (n+2)) =
      a n*c625T b l q (n+1)
    linear_combination -(hinv n)
  have ht1 : Tendsto (fun n : ℕ => c625T b l q (n+1)) atTop (𝓝 1) :=
    ht.comp (tendsto_atTop_atTop.2 fun N => ⟨N,fun n hn => by omega⟩)
  have hd := hprod.div ht1 (one_ne_zero : (1:ℂ)≠0)
  rw [div_one] at hd
  refine Filter.Tendsto.congr' ?_ hd
  filter_upwards [ht1.eventually_ne (one_ne_zero : (1:ℂ)≠0)] with n hn
  change a n*c625T b l q (n+1)/c625T b l q (n+1)=a n
  field_simp [hn]

-- Use the polynomially continued Entry 1.6.1; in particular no
-- nonvanishing condition on the a-dependent product is needed.
private theorem c625H_eval (a q : ℂ) (hq : ‖q‖ < 1) (r : ℕ) :
    c625H (-a) a q 0 r = Entry_1_6_1.correctedRightSeries a (a*q^r) q := by
  have h := Entry_1_6_1.correctedIdentity a (a*q^r) q hq
  change Entry_1_6_1.extendedLeftSeries a (a*q^r) q =
    Entry_1_6_1.correctedRightSeries a (a*q^r) q at h
  rw [← h]
  unfold c625H Entry_1_6_1.extendedLeftSeries
  apply tsum_congr
  intro k
  simp only [c625Term,c625W,Entry_1_6_1.extendedLeftTerm,zero_add,neg_neg,
    mul_pow,← pow_mul]
  rw [pow_add q (k*k) (r*k),show k^2=k*k by ring]
  ring

private theorem c625_affine_same (a q : ℂ) (n : ℕ) :
    Entry_1_6_1.affinePochhammer a a q (n+1) = 0 := by
  induction n with
  | zero =>
    rw [Entry_1_6_1.affinePochhammer_succ]
    simp
  | succ n ih =>
    rw [Entry_1_6_1.affinePochhammer_succ,ih,zero_mul]

private theorem c625_affine_shift (a q : ℂ) (n : ℕ) :
    Entry_1_6_1.affinePochhammer a (a*q) q n =
      a^n * Upstream.finiteQPoch q q n := by
  induction n with
  | zero => simp [Entry_1_6_1.affinePochhammer,Upstream.finiteQPoch_zero]
  | succ n ih =>
    rw [Entry_1_6_1.affinePochhammer_succ,ih,Upstream.finiteQPoch_succ,pow_succ a n]
    ring

private theorem c625_right_shift (a q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    Entry_1_6_1.correctedRightTerm a (a*q) q n =
      (-a)^n*q^(n*(n+1)/2) := by
  unfold Entry_1_6_1.correctedRightTerm
  rw [c625_affine_shift]
  have hd := finiteEulerPochhammer_ne_zero q hq n
  change (-1:ℂ)^n*(a^n*Upstream.finiteQPoch q q n)*
    q^(n*(n+1)/2)/Upstream.finiteQPoch q q n = (-a)^n*q^(n*(n+1)/2)
  calc
    _ = (((-1:ℂ)^n*a^n*q^(n*(n+1)/2))*Upstream.finiteQPoch q q n) /
        Upstream.finiteQPoch q q n := by ring
    _ = (-1:ℂ)^n*a^n*q^(n*(n+1)/2) := mul_div_cancel_right₀ _ hd
    _ = _ := by rw [← mul_pow,neg_one_mul]

private theorem c625_H0 (a q : ℂ) (hq : ‖q‖ < 1) :
    c625H (-a) a q 0 0 = 1 := by
  have h := c625H_eval a q hq 0
  simp only [pow_zero,mul_one] at h
  rw [h]
  unfold Entry_1_6_1.correctedRightSeries
  rw [tsum_eq_single 0]
  · simp [Entry_1_6_1.correctedRightTerm,Entry_1_6_1.affinePochhammer,
      Upstream.finiteQPoch_zero,RNotesQseries.triangular]
  · intro n hn
    cases n with
    | zero => exact (hn rfl).elim
    | succ n =>
      simp [Entry_1_6_1.correctedRightTerm,c625_affine_same]

private theorem c625_H1 (a q : ℂ) (hq : ‖q‖ < 1) :
    c625H (-a) a q 0 1 = (∑' n : ℕ, (-a)^n*q^(n*(n+1)/2)) := by
  have h := c625H_eval a q hq 1
  simp only [pow_one] at h
  rw [h]
  unfold Entry_1_6_1.correctedRightSeries
  exact tsum_congr (c625_right_shift a q hq)

-- Absolute summability follows from the same absolutely summable
-- double series as the audited corrected identity, grouped by total degree.
private theorem c625_theta_summable (a q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => (-a)^n*q^(n*(n+1)/2)) := by
  classical
  let e : (Σ k : ℕ, Finset.HasAntidiagonal.antidiagonal k) ≃ ℕ × ℕ :=
    Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd
  have hdouble := Entry_1_6_1.doubleTerm_summable a (a*q) q hq
  have hsigma : Summable (fun x : Σ k : ℕ, Finset.HasAntidiagonal.antidiagonal k =>
      Entry_1_6_1.doubleTerm a (a*q) q (x.2 : ℕ × ℕ).1 (x.2 : ℕ × ℕ).2) := by
    exact e.summable_iff.mpr hdouble
  have hsum : Summable (fun k : ℕ => ∑' p : Finset.HasAntidiagonal.antidiagonal k,
      Entry_1_6_1.doubleTerm a (a*q) q (p : ℕ × ℕ).1 (p : ℕ × ℕ).2) :=
    hsigma.sigma' (fun _ => (hasSum_fintype _).summable)
  apply hsum.congr
  intro k
  calc
    _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
        Entry_1_6_1.doubleTerm a (a*q) q p.1 p.2 := by
      rw [tsum_fintype]
      exact Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal k)
        (fun p : ℕ × ℕ => Entry_1_6_1.doubleTerm a (a*q) q p.1 p.2)
    _ = Entry_1_6_1.correctedRightTerm a (a*q) q k :=
      Entry_1_6_1.antidiagonalSum_eq_correctedRightTerm a (a*q) q k hq
    _ = _ := c625_right_shift a q hq k

end

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes RNotes.PartII.Chapter01
open Filter
open scoped BigOperators Topology
theorem solution (a q : ℂ) (hq : ‖q‖ < 1) (hreg : ch6RegularCF (ch6MainNum 0 (-a) a q) (fun _ => 1)) :
    Summable (fun n : ℕ => (-a) ^ n * q ^ (n * (n + 1) / 2)) ∧
    ch6HasCF true 1 (ch6MainNum 0 (-a) a q) (fun _ => 1)
      (∑' n : ℕ, (-a) ^ n * q ^ (n * (n + 1) / 2)) := by
  refine ⟨c625_theta_summable a q hq,?_⟩
  have hT0 : c625T (-a) a q 0 = 1 := by
    change c625H (-a) a q 0 0 = 1
    exact c625_H0 a q hq
  have hT1 : c625T (-a) a q 1 = (∑' n : ℕ, (-a)^n*q^(n*(n+1)/2)) := by
    change c625H (-a) a q 0 1 = _
    exact c625_H1 a q hq
  have hne : c625T (-a) a q 0 ≠ 0 := by
    rw [hT0]
    exact one_ne_zero
  obtain ⟨C,hC0,hC⟩ := c625M_bound (-a) a q hq
  have ha : Tendsto (fun n : ℕ => (c625S (-a) a q n).1.2)
      atTop (𝓝 (c625T (-a) a q 0)) :=
    c625_extract (-a) a q hq
      (fun n => (c625S (-a) a q n).1.2) (fun n => (c625S (-a) a q n).1.1)
      (c625T (-a) a q 0) C hC0
      (fun n => (c625S_bound (-a) a q n).1.trans (hC n))
      (fun n => (c625_invariants (-a) a q hq n).1)
  have hd : Tendsto (fun n : ℕ => (c625S (-a) a q n).2.2)
      atTop (𝓝 (c625T (-a) a q 1)) :=
    c625_extract (-a) a q hq
      (fun n => (c625S (-a) a q n).2.2) (fun n => (c625S (-a) a q n).2.1)
      (c625T (-a) a q 1) C hC0
      (fun n => (c625S_bound (-a) a q n).2.2.1.trans (hC n))
      (fun n => (c625_invariants (-a) a q hq n).2)
  have hlim := hd.div ha hne
  rw [hT1,hT0,div_one] at hlim
  unfold ch6HasCF
  simp only [if_true,one_mul]
  constructor
  · exact ha.eventually_ne hne
  · change Tendsto (fun n : ℕ => (c625S (-a) a q n).2.2/(c625S (-a) a q n).1.2)
      atTop (𝓝 (∑' n : ℕ, (-a)^n*q^(n*(n+1)/2)))
    exact hlim
