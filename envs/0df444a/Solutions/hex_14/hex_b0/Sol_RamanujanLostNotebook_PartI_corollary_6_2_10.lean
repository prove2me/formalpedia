-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.corollary_6_2_10
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:32:58.653578+00:00
-- url     : https://prove2.me/submissions/e32e58ea-8f46-46fa-a593-0673adfc82c2

import Definitions.hex_fa.hex_45.Def_RamanujanLostNotebook_PartI_ch06_ch6Continuants
import Definitions.hex_fc.hex_55.Def_RamanujanLostNotebook_PartI_ch06_ch6HasCF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_04.hex_15.Def_RNotes_PartII_Chapter07_EulerExpansion
import Definitions.hex_80.hex_7b.Def_RNotes_PartII_Chapter01_Entry_1_7_3
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.corollary_6_2_10`

Title: Special continued fraction 10.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Corollary 6.2.10, p. 156, eq. (6.2.42).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

open Filter
open scoped BigOperators Topology
open RNotes

noncomputable section

private abbrev c6210P := RNotes.qPochhammerInfinity
private abbrev c6210D (q : ℂ) (n : ℕ) : ℂ := RNotes.Upstream.finiteQPoch q q n

-- W_m = (-q^(m+1);q)_infinity.
private def c6210W (q : ℂ) (m : ℕ) : ℂ := c6210P (-q * q^m) q

private theorem c6210W_step (q : ℂ) (hq : ‖q‖ < 1) (m : ℕ) :
    c6210W q m = (1+q^(m+1))*c6210W q (m+1) := by
  have h := RNotes.qPochhammerInfinity_one_step (-q*q^m) q hq
  have hfac : 1-(-q*q^m) = 1+q^(m+1) := by
    rw [pow_succ]
    ring
  have harg : (-q*q^m)*q = -q*q^(m+1) := by
    rw [pow_succ]
    ring
  rw [hfac,harg] at h
  change RNotes.qPochhammerInfinity (-q*q^m) q =
    (1+q^(m+1))*RNotes.qPochhammerInfinity (-q*q^(m+1)) q
  exact h

private theorem c6210W_lim (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (c6210W q) atTop (𝓝 1) :=
  RNotes.tendsto_qPochhammerInfinity_parameter_qpow (-q) q hq

private theorem c6210_disk (q : ℂ) (hq : ‖q‖ < 1) (a : ℕ) (ha : a ≠ 0) :
    ‖q^a‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq ha

-- This exponent is everywhere natural, including at q=0.
private def c6210E (r k : ℕ) : ℕ := 2*k*(k-1)+(2*r+1)*k

private theorem c6210E_shift (r k : ℕ) :
    c6210E (r+1) k = c6210E r k+2*k := by
  unfold c6210E
  ring

private theorem c6210E_succ (r k : ℕ) :
    c6210E r (k+1) = 2*r+1+c6210E (r+2) k := by
  cases k with
  | zero => simp [c6210E]
  | succ k =>
    simp [c6210E,Nat.succ_eq_add_one,
      show k+1+1-1=k+1 by omega,show k+1-1=k by omega] <;> ring

private def c6210Term (q : ℂ) (m r k : ℕ) : ℂ :=
  q^(c6210E r k) * c6210W (q^2) (m+k) / c6210D (q^2) k

private def c6210H (q : ℂ) (m r : ℕ) : ℂ := ∑' k : ℕ, c6210Term q m r k

private theorem c6210_bounds (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧
      (∀ k : ℕ, ‖(c6210D q k)⁻¹‖ ≤ C) ∧ (∀ m : ℕ, ‖c6210W q m‖ ≤ K) := by
  obtain ⟨C,hC0,hC⟩ := RNotes.PartII.Chapter07.EulerExpansion.inv_bound q hq
  obtain ⟨K,hK⟩ := (Metric.isBounded_range_of_tendsto
    (c6210W q) (c6210W_lim q hq)).exists_norm_le
  exact ⟨C,K,hC0,(norm_nonneg _).trans (hK _ ⟨0,rfl⟩),hC,
    fun m => hK _ ⟨m,rfl⟩⟩

private theorem c6210_term_bound (q : ℂ) (hq : ‖q‖ < 1) (C K : ℝ)
    (hC0 : 0 ≤ C) (hK0 : 0 ≤ K)
    (hC : ∀ k, ‖(c6210D (q^2) k)⁻¹‖ ≤ C) (hK : ∀ m, ‖c6210W (q^2) m‖ ≤ K)
    (m r k : ℕ) :
    ‖c6210Term q m r k‖ ≤ (C*K)*‖q‖^k := by
  have hk : k ≤ c6210E r k := by
    have hh := Nat.mul_le_mul_right k (show 1 ≤ 2*r+1 by omega)
    rw [one_mul] at hh
    unfold c6210E
    omega
  have hp : ‖q‖^(c6210E r k) ≤ ‖q‖^k :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le hk
  rw [c6210Term,div_eq_mul_inv,norm_mul,norm_mul,norm_pow]
  calc
    _ ≤ (‖q‖^k*K)*C :=
      mul_le_mul (mul_le_mul hp (hK (m+k)) (norm_nonneg _) (by positivity))
        (hC k) (norm_nonneg _) (by positivity)
    _ = _ := by ring

private theorem c6210_summable (q : ℂ) (hq : ‖q‖ < 1) (m r : ℕ) :
    Summable (c6210Term q m r) := by
  obtain ⟨C,K,hC0,hK0,hC,hK⟩ := c6210_bounds (q^2) (c6210_disk q hq 2 (by decide))
  exact Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (C*K))
    (c6210_term_bound q hq C K hC0 hK0 hC hK m r)

-- The two elementary shift identities of the normalized series.
private theorem c6210H_bshift (q : ℂ) (hq : ‖q‖ < 1) (m r : ℕ) :
    c6210H q m r = c6210H q (m+1) r + q^(2*m+2)*c6210H q (m+1) (r+1) := by
  have hq2 := c6210_disk q hq 2 (by decide)
  unfold c6210H
  rw [← tsum_mul_left, ← (c6210_summable q hq (m+1) r).tsum_add
    ((c6210_summable q hq (m+1) (r+1)).mul_left (q^(2*m+2)))]
  apply tsum_congr
  intro k
  have hi : m+k+1 = m+1+k := by omega
  have hpow : (q^2)^(m+k+1) = q^(2*m+2)*q^(2*k) := by
    calc
      _ = q^(2*(m+k+1)) := (pow_mul q 2 _).symm
      _ = q^(2*m+2+2*k) := by congr 1 <;> omega
      _ = _ := pow_add q _ _
  have he : q^(c6210E (r+1) k) = q^(c6210E r k)*q^(2*k) := by
    rw [c6210E_shift,pow_add]
  change c6210Term q m r k = c6210Term q (m+1) r k +
    q^(2*m+2)*c6210Term q (m+1) (r+1) k
  simp only [c6210Term]
  rw [c6210W_step (q^2) hq2 (m+k),hpow,hi,he]
  ring

private theorem c6210H_lshift (q : ℂ) (hq : ‖q‖ < 1) (m r : ℕ) :
    c6210H q m r = c6210H q m (r+1) + q^(2*r+1)*c6210H q (m+1) (r+2) := by
  have hq2 := c6210_disk q hq 2 (by decide)
  have hs := c6210_summable q hq m r
  have ht := c6210_summable q hq m (r+1)
  have hdiff : c6210H q m r - c6210H q m (r+1) =
      q^(2*r+1)*c6210H q (m+1) (r+2) := by
    unfold c6210H
    rw [← hs.tsum_sub ht, (hs.sub ht).tsum_eq_zero_add]
    have hz : c6210Term q m r 0 - c6210Term q m (r+1) 0 = 0 := by
      simp [c6210Term,c6210E]
    rw [hz,zero_add,← tsum_mul_left]
    apply tsum_congr
    intro k
    have hD : c6210D (q^2) k ≠ 0 :=
      RNotes.finiteEulerPochhammer_ne_zero (q^2) hq2 k
    have hf : 1-q^2*(q^2)^k ≠ 0 :=
      RNotes.eulerPochhammerFactor_ne_zero (q^2) hq2 k
    have hidx : m+(k+1) = m+1+k := by omega
    have hpow1 : q^(c6210E r (k+1)) =
        q^(2*r+1)*q^(c6210E (r+2) k) := by
      rw [c6210E_succ,pow_add]
    have hpow2 : q^(c6210E (r+1) (k+1)) =
        q^(2*r+1)*q^(c6210E (r+2) k)*(q^2*(q^2)^k) := by
      calc
        _ = q^(c6210E r (k+1))*q^(2*(k+1)) := by rw [c6210E_shift,pow_add]
        _ = _ := by rw [hpow1,pow_mul q 2 (k+1),pow_succ' (q^2) k]
    change c6210Term q m r (k+1) - c6210Term q m (r+1) (k+1) =
      q^(2*r+1)*c6210Term q (m+1) (r+2) k
    simp only [c6210Term,hidx,hpow1,hpow2,c6210D,RNotes.Upstream.finiteQPoch_succ]
    field_simp [hD,hf] <;> ring
  linear_combination hdiff

private theorem c6210H_even_shift (q : ℂ) (hq : ‖q‖ < 1) (m r : ℕ) :
    c6210H q m (r+1) = c6210H q (m+1) (r+2) +
      (q^(2*m+2)+q^(2*r+3))*c6210H q (m+1) (r+3) := by
  have h1 := c6210H_bshift q hq m (r+1)
  have h2 := c6210H_lshift q hq (m+1) (r+1)
  have h3 := c6210H_lshift q hq (m+1) (r+2)
  have h4 := c6210H_bshift q hq (m+1) (r+3)
  rw [show 2*(r+1)+1=2*r+3 by omega] at h2
  rw [show 2*(r+2)+1=2*r+3+2 by omega,pow_add] at h3
  rw [show 2*(m+1)+2=2*m+2+2 by omega,pow_add] at h4
  simp only [Nat.add_assoc] at h1 h2 h3 h4 ⊢
  linear_combination h1+h2+q^(2*m+2)*h3-q^(2*r+3)*h4

private def c6210u (q : ℂ) (n : ℕ) : ℂ :=
  if n%2=1 then q^(2*n-1) else q^n+q^(2*n-1)

private def c6210T (q : ℂ) (n : ℕ) : ℂ := c6210H q (n/2) n

-- The series solve the exact backwards continuant equation at every index.
private theorem c6210T_rec (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    c6210T q n = c6210T q (n+1) + c6210u q (n+1)*c6210T q (n+2) := by
  by_cases he : n%2=0
  · obtain ⟨m,rfl⟩ : ∃ m : ℕ, n=2*m := ⟨n/2,by omega⟩
    have h0 : (2*m)/2=m := by omega
    have h1 : (2*m+1)/2=m := by omega
    have h2 : (2*m+2)/2=m+1 := by omega
    have hu : c6210u q (2*m+1) = q^(2*(2*m)+1) := by
      simp [c6210u,show (2*m+1)%2=1 by omega,
        show 2*(2*m+1)-1=2*(2*m)+1 by omega]
    simpa only [c6210T,h0,h1,h2,hu] using c6210H_lshift q hq m (2*m)
  · obtain ⟨m,rfl⟩ : ∃ m : ℕ, n=2*m+1 := ⟨n/2,by omega⟩
    have h2 : (2*m+1+1)/2=m+1 := by omega
    have h3 : (2*m+1+2)/2=m+1 := by omega
    have h1 : (2*m+1)/2=m := by omega
    have hu : c6210u q (2*m+1+1) = q^(2*m+2)+q^(2*(2*m)+3) := by
      simp [c6210u,show (2*m+1+1)%2=0 by omega,
        show 2*(2*m+1+1)-1=2*(2*m)+3 by omega,
        show 2*m+1+1=2*m+2 by omega]
    simpa only [c6210T,h1,h2,h3,hu,Nat.add_assoc] using c6210H_even_shift q hq m (2*m)

private theorem c6210T_lim (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (c6210T q) atTop (𝓝 1) := by
  have hq2 := c6210_disk q hq 2 (by decide)
  obtain ⟨C,K,hC0,hK0,hC,hK⟩ := c6210_bounds (q^2) hq2
  let g : ℕ → ℂ := fun k => if k=0 then 1 else 0
  have hg : HasSum g 1 := hasSum_ite_eq (0:ℕ) (1:ℂ)
  have hlim (k : ℕ) :
      Tendsto (fun n : ℕ => c6210Term q (n/2) n k) atTop (𝓝 (g k)) := by
    have hidx : Tendsto (fun n : ℕ => n/2+k) atTop atTop :=
      tendsto_atTop_atTop.2 fun b => ⟨2*b,fun n hn => by omega⟩
    have hw := (c6210W_lim (q^2) hq2).comp hidx
    by_cases hk : k=0
    · subst k
      simpa [c6210Term,c6210E,c6210D,g,Function.comp_def,RNotes.Upstream.finiteQPoch_zero] using hw
    · have hidx' : Tendsto (fun n : ℕ => c6210E n k) atTop atTop := by
        refine tendsto_atTop_atTop.2 (fun b => ⟨b,fun n hn => ?_⟩)
        have hh := Nat.mul_le_mul_left (2*n+1) (show 1≤k by omega)
        rw [mul_one] at hh
        unfold c6210E
        omega
      have hp := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp hidx'
      have h := (hp.mul hw).div_const (c6210D (q^2) k)
      simpa [c6210Term,g,hk,Function.comp_def] using h
  have hh := tendsto_tsum_of_dominated_convergence
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (C*K))
    hlim (Filter.Eventually.of_forall fun n k =>
      c6210_term_bound q hq C K hC0 hK0 hC hK (n/2) n k)
  rw [hg.tsum_eq] at hh
  exact hh

-- A summable bound for the partial numerators, including the two parities.
private theorem c6210u_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ‖c6210u q (n+1)‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left 2)
  intro n
  have h1 : ‖q^(n+1)‖ ≤ ‖q‖^n := by
    rw [norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
  have h2 : ‖q^(2*(n+1)-1)‖ ≤ ‖q‖^n := by
    rw [norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
  unfold c6210u
  split_ifs
  · linarith [pow_nonneg (norm_nonneg q) n]
  · calc
      _ ≤ ‖q^(n+1)‖+‖q^(2*(n+1)-1)‖ := norm_add_le _ _
      _ ≤ _ := by linarith

private abbrev c6210S (q : ℂ) (n : ℕ) :=
  ch6Continuants (c6210u q) (fun _ => 1) n

private theorem c6210S_step (q : ℂ) (n : ℕ) :
    c6210S q (n+1) =
      (((c6210S q n).1.2, (c6210S q n).1.2+c6210u q (n+1)*(c6210S q n).1.1),
       ((c6210S q n).2.2, (c6210S q n).2.2+c6210u q (n+1)*(c6210S q n).2.1)) := by
  change ch6Continuants (c6210u q) (fun _ => 1) (n+1) = _
  simp only [ch6Continuants,one_mul]

private theorem c6210_invariants (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    ((c6210S q n).1.2*c6210T q (n+1) +
      (c6210S q n).1.1*(c6210u q (n+1)*c6210T q (n+2)) = c6210T q 0) ∧
    ((c6210S q n).2.2*c6210T q (n+1) +
      (c6210S q n).2.1*(c6210u q (n+1)*c6210T q (n+2)) = c6210T q 1) := by
  induction n with
  | zero =>
    constructor
    · simpa [c6210S,ch6Continuants] using (c6210T_rec q hq 0).symm
    · simp [c6210S,ch6Continuants]
  | succ n ih =>
    rw [c6210S_step]
    simp only [Prod.fst,Prod.snd]
    constructor
    · calc
        _ = (c6210S q n).1.2*c6210T q (n+1) +
              (c6210S q n).1.1*(c6210u q (n+1)*c6210T q (n+2)) := by
                rw [c6210T_rec q hq (n+1)]
                ring
        _ = _ := ih.1
    · calc
        _ = (c6210S q n).2.2*c6210T q (n+1) +
              (c6210S q n).2.1*(c6210u q (n+1)*c6210T q (n+2)) := by
                rw [c6210T_rec q hq (n+1)]
                ring
        _ = _ := ih.2

private def c6210M (q : ℂ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, (1+‖c6210u q (j+1)‖)

private theorem c6210M_nonneg (q : ℂ) (n : ℕ) : 0≤c6210M q n := by
  unfold c6210M
  exact Finset.prod_nonneg fun j _ => by positivity

private theorem c6210M_step (q : ℂ) (n : ℕ) :
    c6210M q (n+1) = c6210M q n*(1+‖c6210u q (n+1)‖) := by
  simp only [c6210M,Finset.prod_range_succ]

private theorem c6210S_bound (q : ℂ) (n : ℕ) :
    ‖(c6210S q n).1.1‖ ≤ c6210M q n ∧ ‖(c6210S q n).1.2‖ ≤ c6210M q n ∧
    ‖(c6210S q n).2.1‖ ≤ c6210M q n ∧ ‖(c6210S q n).2.2‖ ≤ c6210M q n := by
  induction n with
  | zero => simp [c6210S,ch6Continuants,c6210M]
  | succ n ih =>
    have hm : c6210M q n ≤ c6210M q (n+1) := by
      rw [c6210M_step]
      nlinarith [mul_nonneg (c6210M_nonneg q n) (norm_nonneg (c6210u q (n+1)))]
    have hadd (x y : ℂ) (hx : ‖x‖ ≤ c6210M q n) (hy : ‖y‖ ≤ c6210M q n) :
        ‖x+c6210u q (n+1)*y‖ ≤ c6210M q (n+1) := by
      calc
        _ ≤ ‖x‖+‖c6210u q (n+1)‖*‖y‖ := by
          simpa only [norm_mul] using norm_add_le x (c6210u q (n+1)*y)
        _ ≤ c6210M q n+‖c6210u q (n+1)‖*c6210M q n :=
          add_le_add hx (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
        _ = _ := by rw [c6210M_step]; ring
    rw [c6210S_step]
    exact ⟨ih.2.1.trans hm,hadd _ _ ih.2.1 ih.1,ih.2.2.2.trans hm,
      hadd _ _ ih.2.2.2 ih.2.2.1⟩

private theorem c6210M_bound (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0≤C ∧ ∀ n, c6210M q n ≤ C := by
  have hs : Summable (fun n : ℕ => ‖(‖c6210u q (n+1)‖ : ℝ)‖) := by
    apply (c6210u_summable q hq).congr
    intro n
    rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  have hm := (multipliable_one_add_of_summable hs).tendsto_prod_tprod_nat
  obtain ⟨C,hC⟩ := (Metric.isBounded_range_of_tendsto (c6210M q) hm).exists_norm_le
  have hh (n : ℕ) : c6210M q n ≤ C := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (c6210M_nonneg q n)] using hC _ ⟨n,rfl⟩
  exact ⟨C,(c6210M_nonneg q 0).trans (hh 0),hh⟩

-- A bounded preceding continuant multiplied by the vanishing next numerator
-- has a vanishing contribution to the invariant.
private theorem c6210_extract (q : ℂ) (hq : ‖q‖ < 1) (a b : ℕ → ℂ) (z : ℂ)
    (C : ℝ) (hC0 : 0≤C) (hC : ∀ n, ‖b n‖≤C)
    (hinv : ∀ n, a n*c6210T q (n+1) +
      b n*(c6210u q (n+1)*c6210T q (n+2))=z) :
    Tendsto a atTop (𝓝 z) := by
  have ht := c6210T_lim q hq
  obtain ⟨K,hK⟩ := (Metric.isBounded_range_of_tendsto (c6210T q) ht).exists_norm_le
  have hK0 : 0≤K := (norm_nonneg _).trans (hK _ ⟨0,rfl⟩)
  have hK' (n : ℕ) : ‖c6210T q n‖≤K := hK _ ⟨n,rfl⟩
  have hu := (c6210u_summable q hq).tendsto_atTop_zero
  have herr : Tendsto (fun n : ℕ => b n*(c6210u q (n+1)*c6210T q (n+2))) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero,norm_mul]
    have hbound : Tendsto (fun n : ℕ => (C*K)*‖c6210u q (n+1)‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using hu.const_mul (C*K)
    apply squeeze_zero' (Filter.Eventually.of_forall fun _ => by positivity) ?_ hbound
    apply Filter.Eventually.of_forall
    intro n
    calc
      _ ≤ C*(‖c6210u q (n+1)‖*K) :=
        mul_le_mul (hC n) (mul_le_mul_of_nonneg_left (hK' (n+2)) (norm_nonneg _))
          (by positivity) hC0
      _ = _ := by ring
  have hprod : Tendsto (fun n : ℕ => a n*c6210T q (n+1)) atTop (𝓝 z) := by
    have h := (tendsto_const_nhds (x:=z)).sub herr
    rw [sub_zero] at h
    apply h.congr
    intro n
    linear_combination -(hinv n)
  have ht1 : Tendsto (fun n : ℕ => c6210T q (n+1)) atTop (𝓝 1) :=
    ht.comp (tendsto_atTop_atTop.2 fun N => ⟨N,fun n hn => by omega⟩)
  have hd := hprod.div ht1 (one_ne_zero : (1:ℂ)≠0)
  rw [div_one] at hd
  refine Filter.Tendsto.congr' ?_ hd
  filter_upwards [ht1.eventually_ne (one_ne_zero : (1:ℂ)≠0)] with n hn
  change (a n*c6210T q (n+1))/c6210T q (n+1) = a n
  exact mul_div_cancel_right₀ _ hn

-- Evaluation of the two initial tails by Euler's established product identity.
private theorem c6210_tri (k : ℕ) :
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

private theorem c6210_euler (q : ℂ) (hq : ‖q‖ < 1) (r : ℕ) :
    (∑' k : ℕ, q^(c6210E r k)/c6210D (q^4) k) =
      c6210P (-(q^(2*r+1))) (q^4) := by
  have hq4 := c6210_disk q hq 4 (by decide)
  change (∑' k : ℕ, q^(c6210E r k)/c6210D (q^4) k) =
    RNotes.qPochhammerInfinity (-(q^(2*r+1))) (q^4)
  rw [← RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductSeries_eq_product
    (q^4) (-(q^(2*r+1))) hq4]
  unfold RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductSeries
  apply tsum_congr
  intro k
  have hs : (-1:ℂ)^k*(-(q^(2*r+1)))^k = (q^(2*r+1))^k := by
    rw [← mul_pow]
    simp
  have he : c6210E r k =
      (2*r+1)*k+4*RNotes.PartII.Chapter01.Entry_1_6_1.backwardTriangular k := by
    rw [show 4*RNotes.PartII.Chapter01.Entry_1_6_1.backwardTriangular k =
      2*(2*RNotes.PartII.Chapter01.Entry_1_6_1.backwardTriangular k) by ring,c6210_tri]
    unfold c6210E
    ring
  simp only [RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductTerm,c6210D]
  rw [hs, ← pow_mul q (2*r+1) k,
    ← pow_mul q 4 (RNotes.PartII.Chapter01.Entry_1_6_1.backwardTriangular k),
    ← pow_add, ← he]

private theorem c6210H_eval (q : ℂ) (hq : ‖q‖ < 1) (r : ℕ) :
    c6210H q 0 r = c6210W (q^2) 0 * c6210P (-(q^(2*r+1))) (q^4) := by
  have hq2 := c6210_disk q hq 2 (by decide)
  rw [← c6210_euler q hq r,← tsum_mul_left]
  unfold c6210H
  apply tsum_congr
  intro k
  have hw : c6210W (q^2) 0 =
      RNotes.Upstream.finiteQPoch (-(q^2)) (q^2) k*c6210W (q^2) k := by
    simpa [c6210W] using RNotes.qPochhammerInfinity_eq_finite_mul_shift
      (-(q^2)) (q^2) hq2 k
  have hd : c6210D (q^2) k*RNotes.Upstream.finiteQPoch (-(q^2)) (q^2) k =
      c6210D (q^4) k := by
    have hmul := RNotes.finiteQPoch_mul_neg (q^2) (q^2) k
    have hpow : (q^2)^2 = q^4 := by ring
    rw [hpow] at hmul
    change RNotes.Upstream.finiteQPoch (q^2) (q^2) k *
      RNotes.Upstream.finiteQPoch (-(q^2)) (q^2) k =
        RNotes.Upstream.finiteQPoch (q^4) (q^4) k
    exact hmul
  have hd0 : c6210D (q^2) k ≠ 0 := RNotes.finiteEulerPochhammer_ne_zero (q^2) hq2 k
  have hn : RNotes.Upstream.finiteQPoch (-(q^2)) (q^2) k ≠ 0 :=
    RNotes.finiteQPoch_ne_zero_of_norm_lt_one (-(q^2)) (q^2) (by simpa using hq2) hq2 k
  simp only [c6210Term,zero_add]
  rw [hw,← hd]
  field_simp [hd0,hn] <;> ring

private theorem c6210T_initial (q : ℂ) (hq : ‖q‖ < 1) :
    c6210T q 0 = c6210W (q^2) 0*c6210P (-q) (q^4) ∧
    c6210T q 1 = c6210W (q^2) 0*c6210P (-(q^3)) (q^4) := by
  constructor
  · simpa [c6210T] using c6210H_eval q hq 0
  · simpa [c6210T] using c6210H_eval q hq 1

private theorem c6210W_zero_ne (q : ℂ) (hq : ‖q‖ < 1) :
    c6210W (q^2) 0 ≠ 0 := by
  have hq2 := c6210_disk q hq 2 (by decide)
  simpa [c6210W] using RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one
    (-(q^2)) (q^2) (by simpa using hq2) hq2

private theorem c6210P_ne (q : ℂ) (hq : ‖q‖ < 1) :
    c6210P (-q) (q^4) ≠ 0 :=
  RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one
    (-q) (q^4) (by simpa using hq) (c6210_disk q hq 4 (by decide))

private theorem c6210_product_ratio (q : ℂ) (hq : ‖q‖ < 1) :
    c6210T q 1 / c6210T q 0 =
      qPochInf (-q ^ 3) (q ^ 4) / qPochInf (-q) (q ^ 4) := by
  obtain ⟨h0,h1⟩ := c6210T_initial q hq
  have hW := c6210W_zero_ne q hq
  have hP := c6210P_ne q hq
  rw [h0,h1]
  change (c6210W (q^2) 0*c6210P (-(q^3)) (q^4)) /
      (c6210W (q^2) 0*c6210P (-q) (q^4)) =
      c6210P (-(q^3)) (q^4) / c6210P (-q) (q^4)
  field_simp [hW,hP] <;> ring

private theorem c6210T_zero_ne (q : ℂ) (hq : ‖q‖ < 1) : c6210T q 0 ≠ 0 := by
  rw [(c6210T_initial q hq).1]
  exact mul_ne_zero (c6210W_zero_ne q hq) (c6210P_ne q hq)

end

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open Filter
open scoped BigOperators Topology
open RNotes
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    ch6HasCF true 1 ((fun n => if n % 2 = 1 then q ^ (2 * n - 1) else q ^ n + q ^ (2 * n - 1))) (fun _ => 1)
      (qPochInf (-q ^ 3) (q ^ 4) / qPochInf (-q) (q ^ 4)) := by
  obtain ⟨C,hC0,hC⟩ := c6210M_bound q hq
  have ha : Tendsto (fun n : ℕ => (c6210S q n).1.2) atTop (𝓝 (c6210T q 0)) :=
    c6210_extract q hq (fun n => (c6210S q n).1.2) (fun n => (c6210S q n).1.1)
      (c6210T q 0) C hC0 (fun n => (c6210S_bound q n).1.trans (hC n))
      (fun n => (c6210_invariants q hq n).1)
  have hb : Tendsto (fun n : ℕ => (c6210S q n).2.2) atTop (𝓝 (c6210T q 1)) :=
    c6210_extract q hq (fun n => (c6210S q n).2.2) (fun n => (c6210S q n).2.1)
      (c6210T q 1) C hC0 (fun n => (c6210S_bound q n).2.2.1.trans (hC n))
      (fun n => (c6210_invariants q hq n).2)
  have hne := c6210T_zero_ne q hq
  have hlim := hb.div ha hne
  rw [c6210_product_ratio q hq] at hlim
  unfold ch6HasCF
  simp only [if_true,one_mul]
  exact ⟨ha.eventually_ne hne,hlim⟩
