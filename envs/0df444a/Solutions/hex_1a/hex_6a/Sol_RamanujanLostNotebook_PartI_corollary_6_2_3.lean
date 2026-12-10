-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.corollary_6_2_3
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:33:08.50503+00:00
-- url     : https://prove2.me/submissions/5370ed2e-2da4-42a0-bb43-d05324b485f1

import Definitions.hex_fa.hex_45.Def_RamanujanLostNotebook_PartI_ch06_ch6Continuants
import Definitions.hex_e1.hex_24.Def_RamanujanLostNotebook_PartI_ch06_ch6G
import Definitions.hex_fc.hex_55.Def_RamanujanLostNotebook_PartI_ch06_ch6HasCF
import Definitions.hex_40.hex_f5.Def_RamanujanLostNotebook_PartI_ch06_ch6MainNum
import Definitions.hex_60.hex_db.Def_RamanujanLostNotebook_PartI_ch06_ch6RegularCF
import Definitions.hex_3a.hex_9b.Def_RamanujanLostNotebook_PartI_ch06_ch6Term
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial
import Definitions.hex_a6.hex_03.Def_RNotes_PartII_Chapter01_Entry_1_6_1
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.corollary_6_2_3`

Title: Special continued fraction 3.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Corollary 6.2.3, p. 151, eq. (6.2.26).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

open RNotes RNotes.PartII.Chapter01
open Filter
open scoped BigOperators Topology

noncomputable section

private def c623W (b q : ℂ) (m : ℕ) : ℂ :=
  qPochhammerInfinity ((-b*q)*q^m) q

private theorem c623W_step (b q : ℂ) (hq : ‖q‖ < 1) (m : ℕ) :
    c623W b q m = (1+b*q^(m+1))*c623W b q (m+1) := by
  have h := qPochhammerInfinity_one_step ((-b*q)*q^m) q hq
  have hf : 1-(-b*q)*q^m = 1+b*q^(m+1) := by
    rw [pow_succ] <;> ring
  have ha : ((-b*q)*q^m)*q = (-b*q)*q^(m+1) := by
    rw [pow_succ] <;> ring
  rw [hf,ha] at h
  unfold c623W
  exact h

private theorem c623W_lim (b q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (c623W b q) atTop (𝓝 1) :=
  tendsto_qPochhammerInfinity_parameter_qpow (-b*q) q hq

private theorem c623B_ne (b q : ℂ) (hb : ∀ k : ℕ, 1+b*q^(k+1) ≠ 0)
    (n : ℕ) : Upstream.finiteQPoch (-b*q) q n ≠ 0 := by
  apply finiteQPoch_ne_zero_of_factors
  intro k
  change 1-(-b*q)*q^k ≠ 0
  rw [show 1-(-b*q)*q^k = 1+b*q^(k+1) by rw [pow_succ]; ring]
  exact hb k

private theorem c623W_ne (b q : ℂ) (hq : ‖q‖ < 1)
    (hb : ∀ k : ℕ, 1+b*q^(k+1) ≠ 0) : c623W b q 0 ≠ 0 := by
  unfold c623W
  rw [pow_zero,mul_one]
  exact qPochhammerInfinity_ne_zero_of_finiteQPoch (-b*q) q hq
    (c623B_ne b q hb)

private def c623Term (b l q : ℂ) (m r k : ℕ) : ℂ :=
  l^k * q^(k*k+r*k) * c623W b q (m+k) / Upstream.finiteQPoch q q k

private def c623H (b l q : ℂ) (m r : ℕ) : ℂ :=
  ∑' k : ℕ, c623Term b l q m r k

private theorem c623Term_factor (b l q : ℂ) (m r k : ℕ) :
    c623Term b l q m r k =
      Entry_1_6_1.squareTerm l q k * q^(r*k) * c623W b q (m+k) := by
  unfold c623Term Entry_1_6_1.squareTerm
  rw [show k^2=k*k by ring, pow_add q (k*k) (r*k)]
  ring

private theorem c623W_bound (b q : ℂ) (hq : ‖q‖ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m : ℕ, ‖c623W b q m‖ ≤ K := by
  obtain ⟨K,hK⟩ := (Metric.isBounded_range_of_tendsto
    (c623W b q) (c623W_lim b q hq)).exists_norm_le
  exact ⟨K,(norm_nonneg _).trans (hK _ ⟨0,rfl⟩),
    fun m => hK _ ⟨m,rfl⟩⟩

private theorem c623Term_bound (b l q : ℂ) (hq : ‖q‖ < 1)
    (K : ℝ) (hK0 : 0 ≤ K) (hK : ∀ m, ‖c623W b q m‖ ≤ K)
    (m r k : ℕ) :
    ‖c623Term b l q m r k‖ ≤ K * ‖Entry_1_6_1.squareTerm l q k‖ := by
  have hp : ‖q^(r*k)‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg q) hq.le
  rw [c623Term_factor,norm_mul,norm_mul]
  calc
    _ ≤ (‖Entry_1_6_1.squareTerm l q k‖ * 1) * K :=
      mul_le_mul (mul_le_mul_of_nonneg_left hp (norm_nonneg _))
        (hK (m+k)) (norm_nonneg _) (by positivity)
    _ = _ := by ring

private theorem c623_summable (b l q : ℂ) (hq : ‖q‖ < 1) (m r : ℕ) :
    Summable (c623Term b l q m r) := by
  obtain ⟨K,hK0,hK⟩ := c623W_bound b q hq
  have hs : Summable (Entry_1_6_1.squareTerm l q) :=
    Entry_1_6_1.squareTerm_summable l q hq
  exact Summable.of_norm_bounded (hs.norm.mul_left K)
    (c623Term_bound b l q hq K hK0 hK m r)

-- Removing the first factor of the infinite product shifts m.
private theorem c623H_bshift (b l q : ℂ) (hq : ‖q‖ < 1) (m r : ℕ) :
    c623H b l q m r =
      c623H b l q (m+1) r + (b*q^(m+1))*c623H b l q (m+1) (r+1) := by
  unfold c623H
  rw [← tsum_mul_left, ← (c623_summable b l q hq (m+1) r).tsum_add
    ((c623_summable b l q hq (m+1) (r+1)).mul_left (b*q^(m+1)))]
  apply tsum_congr
  intro k
  have hi : m+k+1 = m+1+k := by omega
  have hpow : q^(m+k+1) = q^(m+1)*q^k := by
    rw [← pow_add,hi]
  have he : q^(k*k+(r+1)*k) = q^(k*k+r*k)*q^k := by
    rw [← pow_add]
    congr 1
    ring
  simp only [c623Term]
  rw [c623W_step b q hq (m+k),hpow,hi,he]
  ring

-- Subtraction of adjacent lambda shifts removes (1-q^k) from (q;q)_k.
private theorem c623H_lshift (b l q : ℂ) (hq : ‖q‖ < 1) (m r : ℕ) :
    c623H b l q m r =
      c623H b l q m (r+1) + (l*q^(r+1))*c623H b l q (m+1) (r+2) := by
  have hs := c623_summable b l q hq m r
  have ht := c623_summable b l q hq m (r+1)
  have hdiff : c623H b l q m r - c623H b l q m (r+1) =
      (l*q^(r+1))*c623H b l q (m+1) (r+2) := by
    unfold c623H
    rw [← hs.tsum_sub ht, (hs.sub ht).tsum_eq_zero_add]
    have hz : c623Term b l q m r 0 - c623Term b l q m (r+1) 0 = 0 := by
      simp [c623Term]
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
    simp only [c623Term,hidx,hpow1,hpow2,pow_succ l,Upstream.finiteQPoch_succ]
    field_simp [hD,hf] <;> ring
  linear_combination hdiff

private theorem c623H_even_shift (b l q : ℂ) (hq : ‖q‖ < 1) (m r : ℕ) :
    c623H b l q m (r+1) = c623H b l q (m+1) (r+2) +
      (b*q^(m+1)+l*q^(r+2))*c623H b l q (m+1) (r+3) := by
  have h1 := c623H_bshift b l q hq m (r+1)
  have h2 := c623H_lshift b l q hq (m+1) (r+1)
  have h3 := c623H_lshift b l q hq (m+1) (r+2)
  have h4 := c623H_bshift b l q hq (m+1) (r+3)
  simp only [Nat.add_assoc] at h1 h2 h3 h4
  simp only [pow_add,pow_one] at h1 h2 h3 h4 ⊢
  linear_combination h1 + h2 + (b*(q^m*q))*h3 - (l*(q^r*q^2))*h4

private abbrev c623u (b l q : ℂ) := ch6MainNum 0 b l q

private def c623T (b l q : ℂ) (n : ℕ) : ℂ := c623H b l q (n/2) n

private theorem c623T_rec (b l q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    c623T b l q n = c623T b l q (n+1) +
      c623u b l q (n+1)*c623T b l q (n+2) := by
  by_cases he : n%2=0
  · obtain ⟨m,rfl⟩ : ∃ m : ℕ, n=2*m := ⟨n/2,by omega⟩
    have h0 : (2*m)/2=m := by omega
    have h1 : (2*m+1)/2=m := by omega
    have h2 : (2*m+2)/2=m+1 := by omega
    have hu : c623u b l q (2*m+1) = l*q^(2*m+1) := by
      simp [c623u,ch6MainNum,show (2*m+1)%2=1 by omega]
    simpa only [c623T,h0,h1,h2,hu] using c623H_lshift b l q hq m (2*m)
  · obtain ⟨m,rfl⟩ : ∃ m : ℕ, n=2*m+1 := ⟨n/2,by omega⟩
    have h1 : (2*m+1)/2=m := by omega
    have h2 : (2*m+2)/2=m+1 := by omega
    have h3 : (2*m+3)/2=m+1 := by omega
    have hu : c623u b l q (2*m+2) = b*q^(m+1)+l*q^(2*m+2) := by
      simp [c623u,ch6MainNum,show (2*m+2)%2=0 by omega,h2]
    simpa only [c623T,h1,h2,h3,hu] using c623H_even_shift b l q hq m (2*m)

private theorem c623T_lim (b l q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (c623T b l q) atTop (𝓝 1) := by
  obtain ⟨K,hK0,hK⟩ := c623W_bound b q hq
  have hs : Summable (Entry_1_6_1.squareTerm l q) :=
    Entry_1_6_1.squareTerm_summable l q hq
  let g : ℕ → ℂ := fun k => if k=0 then 1 else 0
  have hg : HasSum g 1 := hasSum_ite_eq (0:ℕ) (1:ℂ)
  have hlim (k : ℕ) :
      Tendsto (fun n : ℕ => c623Term b l q (n/2) n k) atTop (𝓝 (g k)) := by
    have hidx : Tendsto (fun n : ℕ => n/2+k) atTop atTop :=
      tendsto_atTop_atTop.2 fun B => ⟨2*B,fun n hn => by omega⟩
    have hw : Tendsto (fun n : ℕ => c623W b q (n/2+k)) atTop (𝓝 1) :=
      (c623W_lim b q hq).comp hidx
    by_cases hk : k=0
    · subst k
      have heq : (fun n : ℕ => c623Term b l q (n/2) n 0) =
          (fun n : ℕ => c623W b q (n/2+0)) := by
        funext n
        simp [c623Term,Upstream.finiteQPoch_zero]
      rw [heq]
      change Tendsto (fun n : ℕ => c623W b q (n/2+0)) atTop (𝓝 1)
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
        (fun n : ℕ => l^k*q^(k*k+n*k)*c623W b q (n/2+k) /
          Upstream.finiteQPoch q q k) atTop
        (𝓝 ((l^k*0)*1 / Upstream.finiteQPoch q q k)) at h
      simp only [g,if_neg hk]
      change Tendsto
        (fun n : ℕ => l^k*q^(k*k+n*k)*c623W b q (n/2+k) /
          Upstream.finiteQPoch q q k) atTop (𝓝 0)
      simpa only [mul_zero,zero_mul,zero_div] using h
  have hh := tendsto_tsum_of_dominated_convergence (hs.norm.mul_left K)
    hlim (Filter.Eventually.of_forall fun n k =>
      c623Term_bound b l q hq K hK0 hK (n/2) n k)
  rw [hg.tsum_eq] at hh
  change Tendsto (fun n : ℕ => ∑' k : ℕ, c623Term b l q (n/2) n k)
    atTop (𝓝 1)
  exact hh

-- Both families of partial numerators have a summable geometric majorant.
private theorem c623u_summable (b l q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ‖c623u b l q (n+1)‖) := by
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

private abbrev c623S (b l q : ℂ) (n : ℕ) :=
  ch6Continuants (c623u b l q) (fun _ => 1) n

private theorem c623S_step (b l q : ℂ) (n : ℕ) :
    c623S b l q (n+1) =
      (((c623S b l q n).1.2,
        (c623S b l q n).1.2+c623u b l q (n+1)*(c623S b l q n).1.1),
       ((c623S b l q n).2.2,
        (c623S b l q n).2.2+c623u b l q (n+1)*(c623S b l q n).2.1)) := by
  change ch6Continuants (c623u b l q) (fun _ => 1) (n+1) = _
  rw [ch6Continuants]
  simp only [one_mul]

private theorem c623_invariants (b l q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    ((c623S b l q n).1.2*c623T b l q (n+1) +
      (c623S b l q n).1.1*(c623u b l q (n+1)*c623T b l q (n+2)) =
        c623T b l q 0) ∧
    ((c623S b l q n).2.2*c623T b l q (n+1) +
      (c623S b l q n).2.1*(c623u b l q (n+1)*c623T b l q (n+2)) =
        c623T b l q 1) := by
  induction n with
  | zero =>
    constructor
    · simpa [c623S,ch6Continuants] using (c623T_rec b l q hq 0).symm
    · simp [c623S,ch6Continuants]
  | succ n ih =>
    rw [c623S_step]
    simp only [Prod.fst,Prod.snd]
    constructor
    · calc
        _ = (c623S b l q n).1.2*c623T b l q (n+1) +
              (c623S b l q n).1.1*(c623u b l q (n+1)*c623T b l q (n+2)) := by
                rw [c623T_rec b l q hq (n+1)]
                ring
        _ = _ := ih.1
    · calc
        _ = (c623S b l q n).2.2*c623T b l q (n+1) +
              (c623S b l q n).2.1*(c623u b l q (n+1)*c623T b l q (n+2)) := by
                rw [c623T_rec b l q hq (n+1)]
                ring
        _ = _ := ih.2

private def c623M (b l q : ℂ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, (1+‖c623u b l q (j+1)‖)

private theorem c623M_nonneg (b l q : ℂ) (n : ℕ) : 0≤c623M b l q n := by
  unfold c623M
  exact Finset.prod_nonneg fun j _ => by positivity

private theorem c623M_step (b l q : ℂ) (n : ℕ) :
    c623M b l q (n+1) = c623M b l q n*(1+‖c623u b l q (n+1)‖) := by
  simp only [c623M,Finset.prod_range_succ]

private theorem c623S_bound (b l q : ℂ) (n : ℕ) :
    ‖(c623S b l q n).1.1‖ ≤ c623M b l q n ∧
    ‖(c623S b l q n).1.2‖ ≤ c623M b l q n ∧
    ‖(c623S b l q n).2.1‖ ≤ c623M b l q n ∧
    ‖(c623S b l q n).2.2‖ ≤ c623M b l q n := by
  induction n with
  | zero => simp [c623S,ch6Continuants,c623M]
  | succ n ih =>
    have hm : c623M b l q n ≤ c623M b l q (n+1) := by
      rw [c623M_step]
      nlinarith [mul_nonneg (c623M_nonneg b l q n) (norm_nonneg (c623u b l q (n+1)))]
    have hadd (x y : ℂ) (hx : ‖x‖ ≤ c623M b l q n) (hy : ‖y‖ ≤ c623M b l q n) :
        ‖x+c623u b l q (n+1)*y‖ ≤ c623M b l q (n+1) := by
      calc
        _ ≤ ‖x‖+‖c623u b l q (n+1)‖*‖y‖ := by
          simpa only [norm_mul] using norm_add_le x (c623u b l q (n+1)*y)
        _ ≤ c623M b l q n+‖c623u b l q (n+1)‖*c623M b l q n :=
          add_le_add hx (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
        _ = _ := by rw [c623M_step]; ring
    rw [c623S_step]
    exact ⟨ih.2.1.trans hm,hadd _ _ ih.2.1 ih.1,ih.2.2.2.trans hm,
      hadd _ _ ih.2.2.2 ih.2.2.1⟩

private theorem c623M_bound (b l q : ℂ) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0≤C ∧ ∀ n, c623M b l q n ≤ C := by
  have hs : Summable (fun n : ℕ => ‖(‖c623u b l q (n+1)‖ : ℝ)‖) := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] using c623u_summable b l q hq
  have hm : Tendsto (c623M b l q) atTop
      (𝓝 (∏' j : ℕ, (1+‖c623u b l q (j+1)‖))) :=
    (multipliable_one_add_of_summable hs).tendsto_prod_tprod_nat
  obtain ⟨C,hC⟩ := (Metric.isBounded_range_of_tendsto (c623M b l q) hm).exists_norm_le
  have hh (n : ℕ) : c623M b l q n ≤ C := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (c623M_nonneg b l q n)] using hC _ ⟨n,rfl⟩
  exact ⟨C,(c623M_nonneg b l q 0).trans (hh 0),hh⟩

private theorem c623_extract (b l q : ℂ) (hq : ‖q‖ < 1)
    (a p : ℕ → ℂ) (z : ℂ) (C : ℝ) (hC0 : 0≤C) (hC : ∀ n, ‖p n‖≤C)
    (hinv : ∀ n, a n*c623T b l q (n+1) +
      p n*(c623u b l q (n+1)*c623T b l q (n+2))=z) :
    Tendsto a atTop (𝓝 z) := by
  have ht := c623T_lim b l q hq
  obtain ⟨K,hK⟩ := (Metric.isBounded_range_of_tendsto (c623T b l q) ht).exists_norm_le
  have hK0 : 0≤K := (norm_nonneg _).trans (hK _ ⟨0,rfl⟩)
  have hK' (n : ℕ) : ‖c623T b l q n‖≤K := hK _ ⟨n,rfl⟩
  have hu := (c623u_summable b l q hq).tendsto_atTop_zero
  have herr : Tendsto (fun n : ℕ => p n*(c623u b l q (n+1)*c623T b l q (n+2))) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero,norm_mul]
    have hbound : Tendsto (fun n : ℕ => (C*K)*‖c623u b l q (n+1)‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using hu.const_mul (C*K)
    apply squeeze_zero' (Filter.Eventually.of_forall fun _ => by positivity) ?_ hbound
    apply Filter.Eventually.of_forall
    intro n
    calc
      _ ≤ C*(‖c623u b l q (n+1)‖*K) :=
        mul_le_mul (hC n) (mul_le_mul_of_nonneg_left (hK' (n+2)) (norm_nonneg _))
          (by positivity) hC0
      _ = _ := by ring
  have hprod : Tendsto (fun n : ℕ => a n*c623T b l q (n+1)) atTop (𝓝 z) := by
    have h := (tendsto_const_nhds (x:=z)).sub herr
    rw [sub_zero] at h
    apply h.congr
    intro n
    change z - p n*(c623u b l q (n+1)*c623T b l q (n+2)) =
      a n*c623T b l q (n+1)
    linear_combination -(hinv n)
  have ht1 : Tendsto (fun n : ℕ => c623T b l q (n+1)) atTop (𝓝 1) :=
    ht.comp (tendsto_atTop_atTop.2 fun N => ⟨N,fun n hn => by omega⟩)
  have hd := hprod.div ht1 (one_ne_zero : (1:ℂ)≠0)
  rw [div_one] at hd
  refine Filter.Tendsto.congr' ?_ hd
  filter_upwards [ht1.eventually_ne (one_ne_zero : (1:ℂ)≠0)] with n hn
  change a n*c623T b l q (n+1)/c623T b l q (n+1)=a n
  field_simp [hn]

-- Bridge the generated finite product to the audited upstream product.
private theorem c623_qPoch (a q : ℂ) (n : ℕ) :
    qPoch a q n = Upstream.finiteQPoch a q n := by
  unfold qPoch
  exact (finiteQPoch_eq_prod_range a q n).symm

private theorem c623_back_succ (n : ℕ) :
    Entry_1_6_1.backwardTriangular (n+1) =
      Entry_1_6_1.backwardTriangular n+n := by
  have ha := Entry_1_6_1.backwardTriangular_add n
  have hb := Entry_1_6_1.backwardTriangular_add (n+1)
  have hc := RNotesQseries.triangular_succ n
  change RNotesQseries.triangular (n+1) =
    RNotesQseries.triangular n+(n+1) at hc
  omega

private theorem c623_product (l q : ℂ) (n : ℕ) :
    (∏ k ∈ Finset.range n, (l*q^k)) =
      l^n*q^Entry_1_6_1.backwardTriangular n := by
  induction n with
  | zero => simp [Entry_1_6_1.backwardTriangular]
  | succ n ih =>
    rw [Finset.prod_range_succ,ih,c623_back_succ,
      pow_add q (Entry_1_6_1.backwardTriangular n) n,pow_succ l]
    ring

private theorem c623_numerator (l q : ℂ) (n : ℕ) :
    (∏ k ∈ Finset.range n, ((0:ℂ)+l*q^k)) * q^(n*(n+1)/2) =
      l^n*q^(n*n) := by
  have ha := Entry_1_6_1.backwardTriangular_add n
  have hb := RNotesQseries.two_mul_triangular n
  change Entry_1_6_1.backwardTriangular n+n = n*(n+1)/2 at ha
  change 2*(n*(n+1)/2)=n*(n+1) at hb
  have hc : n*(n+1)=n*n+n := by ring
  have he : Entry_1_6_1.backwardTriangular n+n*(n+1)/2=n*n := by
    omega
  simp only [zero_add,c623_product]
  calc
    _ = l^n*(q^Entry_1_6_1.backwardTriangular n*q^(n*(n+1)/2)) := by ring
    _ = _ := by rw [← pow_add,he]

private theorem c623_term_original (b l q : ℂ) (hq : ‖q‖ < 1)
    (hb : ∀ k : ℕ, 1+b*q^(k+1) ≠ 0) (r k : ℕ) :
    c623Term b l q 0 r k =
      c623W b q 0 * ch6Term 0 b (l*q^r) q k := by
  have hw : c623W b q 0 = Upstream.finiteQPoch (-b*q) q k*c623W b q k := by
    unfold c623W
    rw [pow_zero,mul_one]
    exact qPochhammerInfinity_eq_finite_mul_shift (-b*q) q hq k
  have hD := finiteEulerPochhammer_ne_zero q hq k
  have hB := c623B_ne b q hb k
  unfold c623Term ch6Term
  simp only [Nat.zero_add]
  rw [c623_numerator (l*q^r) q k, c623_qPoch q q k,
    c623_qPoch (-b*q) q k, hw,
    mul_pow l (q^r) k,← pow_mul q r k,pow_add q (k*k) (r*k)]
  have hB' : Upstream.finiteQPoch (-(q*b)) q k ≠ 0 := by
    rw [show -(q*b) = -b*q by ring]
    exact hB
  field_simp [hD,hB] <;> ring <;>
    simp only [mul_assoc, mul_inv_cancel₀ hB', mul_one]

private theorem c623_original_summable (b l q : ℂ) (hq : ‖q‖ < 1)
    (hb : ∀ k : ℕ, 1+b*q^(k+1) ≠ 0) (r : ℕ) :
    Summable (ch6Term 0 b (l*q^r) q) := by
  have hW := c623W_ne b q hq hb
  have hs := (c623_summable b l q hq 0 r).mul_left (c623W b q 0)⁻¹
  apply hs.congr
  intro k
  change (c623W b q 0)⁻¹*c623Term b l q 0 r k =
    ch6Term 0 b (l*q^r) q k
  rw [c623_term_original b l q hq hb r k,← mul_assoc,inv_mul_cancel₀ hW,one_mul]

private theorem c623H_original (b l q : ℂ) (hq : ‖q‖ < 1)
    (hb : ∀ k : ℕ, 1+b*q^(k+1) ≠ 0) (r : ℕ) :
    c623H b l q 0 r = c623W b q 0 * ch6G 0 b (l*q^r) q := by
  unfold c623H ch6G
  rw [← tsum_mul_left]
  exact tsum_congr (c623_term_original b l q hq hb r)

end

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes RNotes.PartII.Chapter01
open Filter
open scoped BigOperators Topology
theorem solution (b l q : ℂ) (hq : ‖q‖ < 1) (hb : ∀ k : ℕ, 1 + b * q ^ (k + 1) ≠ 0) (hG : ch6G 0 b l q ≠ 0) (hreg : ch6RegularCF (ch6MainNum 0 b l q) (fun _ => 1)) :
    Summable (ch6Term 0 b l q) ∧
    Summable (ch6Term 0 b (l * q) q) ∧
    ch6HasCF true 1 (ch6MainNum 0 b l q) (fun _ => 1)
      (ch6G 0 b (l * q) q / ch6G 0 b l q) := by
  have hsum0 : Summable (ch6Term 0 b l q) := by
    simpa only [pow_zero,mul_one] using c623_original_summable b l q hq hb 0
  have hsum1 : Summable (ch6Term 0 b (l*q) q) := by
    simpa only [pow_one] using c623_original_summable b l q hq hb 1
  refine ⟨hsum0,hsum1,?_⟩
  have hW := c623W_ne b q hq hb
  have hT0 : c623T b l q 0 = c623W b q 0*ch6G 0 b l q := by
    change c623H b l q 0 0 = _
    simpa only [pow_zero,mul_one] using c623H_original b l q hq hb 0
  have hT1 : c623T b l q 1 = c623W b q 0*ch6G 0 b (l*q) q := by
    change c623H b l q 0 1 = _
    simpa only [pow_one] using c623H_original b l q hq hb 1
  have hne : c623T b l q 0 ≠ 0 := by
    rw [hT0]
    exact mul_ne_zero hW hG
  obtain ⟨C,hC0,hC⟩ := c623M_bound b l q hq
  have ha : Tendsto (fun n : ℕ => (c623S b l q n).1.2) atTop (𝓝 (c623T b l q 0)) :=
    c623_extract b l q hq (fun n => (c623S b l q n).1.2) (fun n => (c623S b l q n).1.1)
      (c623T b l q 0) C hC0 (fun n => (c623S_bound b l q n).1.trans (hC n))
      (fun n => (c623_invariants b l q hq n).1)
  have hd : Tendsto (fun n : ℕ => (c623S b l q n).2.2) atTop (𝓝 (c623T b l q 1)) :=
    c623_extract b l q hq (fun n => (c623S b l q n).2.2) (fun n => (c623S b l q n).2.1)
      (c623T b l q 1) C hC0 (fun n => (c623S_bound b l q n).2.2.1.trans (hC n))
      (fun n => (c623_invariants b l q hq n).2)
  have hratio : c623T b l q 1 / c623T b l q 0 =
      ch6G 0 b (l*q) q / ch6G 0 b l q := by
    rw [hT0,hT1]
    field_simp [hW,hG] <;> ring
  have hlim := hd.div ha hne
  rw [hratio] at hlim
  unfold ch6HasCF
  simp only [if_true,one_mul]
  constructor
  · exact ha.eventually_ne hne
  · change Tendsto (fun n : ℕ => (c623S b l q n).2.2/(c623S b l q n).1.2)
      atTop (𝓝 (ch6G 0 b (l*q) q / ch6G 0 b l q))
    exact hlim
