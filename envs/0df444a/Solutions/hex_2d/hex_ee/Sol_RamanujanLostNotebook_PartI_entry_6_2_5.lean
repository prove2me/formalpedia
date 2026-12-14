-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_6_2_5
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-14T08:33:29.450262+00:00
-- url     : https://prove2.me/submissions/45aebbf6-2723-4075-b9b7-dd2f13a4f16a

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_a6.hex_03.Def_RNotes_PartII_Chapter01_Entry_1_6_1
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial
import Definitions.hex_04.hex_15.Def_RNotes_PartII_Chapter07_EulerExpansion
import Theorems.hex_0a.hex_9c.Thm_RamanujanLostNotebook_PartI_lemma_6_2_2_i
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial
import Definitions.hex_04.hex_15.Def_RNotes_PartII_Chapter07_EulerExpansion
import Definitions.hex_3f.hex_77.Def_RNotes_Foundation_FiniteAnalyticQPochhammer
import Definitions.hex_c3.hex_68.Def_RNotes_Foundation_FiniteQPochhammer
import Mathlib
import Definitions.hex_fa.hex_45.Def_RamanujanLostNotebook_PartI_ch06_ch6Continuants
import Definitions.hex_e1.hex_24.Def_RamanujanLostNotebook_PartI_ch06_ch6G
import Definitions.hex_fc.hex_55.Def_RamanujanLostNotebook_PartI_ch06_ch6HasCF
import Definitions.hex_60.hex_db.Def_RamanujanLostNotebook_PartI_ch06_ch6RegularCF
import Definitions.hex_3a.hex_9b.Def_RamanujanLostNotebook_PartI_ch06_ch6Term

section

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_6_3_1_ii`

Title: Representation ii of the g ratio.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Entry 6.3.1, p. 159, eq. (ii).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

open RNotes RNotes.PartII.Chapter01
open Filter
open scoped BigOperators Topology

noncomputable section

private def e631iiW (b q : ℂ) (m : ℕ) : ℂ :=
  qPochhammerInfinity ((-b*q)*q^m) q

private theorem e631iiW_step (b q : ℂ) (hq : ‖q‖ < 1) (m : ℕ) :
    e631iiW b q m = (1+b*q^(m+1))*e631iiW b q (m+1) := by
  have h := qPochhammerInfinity_one_step ((-b*q)*q^m) q hq
  have hf : 1-(-b*q)*q^m = 1+b*q^(m+1) := by
    rw [pow_succ] <;> ring
  have ha : ((-b*q)*q^m)*q = (-b*q)*q^(m+1) := by
    rw [pow_succ] <;> ring
  rw [hf,ha] at h
  unfold e631iiW
  exact h

private theorem e631iiW_lim (b q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (e631iiW b q) atTop (𝓝 1) :=
  tendsto_qPochhammerInfinity_parameter_qpow (-b*q) q hq

private theorem e631iiB_ne (b q : ℂ) (hb : ∀ k : ℕ, 1+b*q^(k+1) ≠ 0)
    (n : ℕ) : Upstream.finiteQPoch (-b*q) q n ≠ 0 := by
  apply finiteQPoch_ne_zero_of_factors
  intro k
  change 1-(-b*q)*q^k ≠ 0
  rw [show 1-(-b*q)*q^k = 1+b*q^(k+1) by rw [pow_succ]; ring]
  exact hb k

private theorem e631iiW_ne (b q : ℂ) (hq : ‖q‖ < 1)
    (hb : ∀ k : ℕ, 1+b*q^(k+1) ≠ 0) : e631iiW b q 0 ≠ 0 := by
  unfold e631iiW
  rw [pow_zero,mul_one]
  exact qPochhammerInfinity_ne_zero_of_finiteQPoch (-b*q) q hq
    (e631iiB_ne b q hb)

private def e631iiTerm (b l q : ℂ) (m r k : ℕ) : ℂ :=
  l^k * q^(k*k+r*k) * e631iiW b q (m+k) / Upstream.finiteQPoch q q k

private def e631iiH (b l q : ℂ) (m r : ℕ) : ℂ :=
  ∑' k : ℕ, e631iiTerm b l q m r k

private theorem e631iiTerm_factor (b l q : ℂ) (m r k : ℕ) :
    e631iiTerm b l q m r k =
      Entry_1_6_1.squareTerm l q k * q^(r*k) * e631iiW b q (m+k) := by
  unfold e631iiTerm Entry_1_6_1.squareTerm
  rw [show k^2=k*k by ring, pow_add q (k*k) (r*k)]
  ring

private theorem e631iiW_bound (b q : ℂ) (hq : ‖q‖ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m : ℕ, ‖e631iiW b q m‖ ≤ K := by
  obtain ⟨K,hK⟩ := (Metric.isBounded_range_of_tendsto
    (e631iiW b q) (e631iiW_lim b q hq)).exists_norm_le
  exact ⟨K,(norm_nonneg _).trans (hK _ ⟨0,rfl⟩),
    fun m => hK _ ⟨m,rfl⟩⟩

private theorem e631iiTerm_bound (b l q : ℂ) (hq : ‖q‖ < 1)
    (K : ℝ) (hK0 : 0 ≤ K) (hK : ∀ m, ‖e631iiW b q m‖ ≤ K)
    (m r k : ℕ) :
    ‖e631iiTerm b l q m r k‖ ≤ K * ‖Entry_1_6_1.squareTerm l q k‖ := by
  have hp : ‖q^(r*k)‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg q) hq.le
  rw [e631iiTerm_factor,norm_mul,norm_mul]
  calc
    _ ≤ (‖Entry_1_6_1.squareTerm l q k‖ * 1) * K :=
      mul_le_mul (mul_le_mul_of_nonneg_left hp (norm_nonneg _))
        (hK (m+k)) (norm_nonneg _) (by positivity)
    _ = _ := by ring

private theorem e631ii_summable (b l q : ℂ) (hq : ‖q‖ < 1) (m r : ℕ) :
    Summable (e631iiTerm b l q m r) := by
  obtain ⟨K,hK0,hK⟩ := e631iiW_bound b q hq
  have hs : Summable (Entry_1_6_1.squareTerm l q) :=
    Entry_1_6_1.squareTerm_summable l q hq
  exact Summable.of_norm_bounded (hs.norm.mul_left K)
    (e631iiTerm_bound b l q hq K hK0 hK m r)

-- Removing the first factor of the infinite product shifts m.
private theorem e631iiH_bshift (b l q : ℂ) (hq : ‖q‖ < 1) (m r : ℕ) :
    e631iiH b l q m r =
      e631iiH b l q (m+1) r + (b*q^(m+1))*e631iiH b l q (m+1) (r+1) := by
  unfold e631iiH
  rw [← tsum_mul_left, ← (e631ii_summable b l q hq (m+1) r).tsum_add
    ((e631ii_summable b l q hq (m+1) (r+1)).mul_left (b*q^(m+1)))]
  apply tsum_congr
  intro k
  have hi : m+k+1 = m+1+k := by omega
  have hpow : q^(m+k+1) = q^(m+1)*q^k := by
    rw [← pow_add,hi]
  have he : q^(k*k+(r+1)*k) = q^(k*k+r*k)*q^k := by
    rw [← pow_add]
    congr 1
    ring
  simp only [e631iiTerm]
  rw [e631iiW_step b q hq (m+k),hpow,hi,he]
  ring

-- Subtraction of adjacent lambda shifts removes (1-q^k) from (q;q)_k.
private theorem e631iiH_lshift (b l q : ℂ) (hq : ‖q‖ < 1) (m r : ℕ) :
    e631iiH b l q m r =
      e631iiH b l q m (r+1) + (l*q^(r+1))*e631iiH b l q (m+1) (r+2) := by
  have hs := e631ii_summable b l q hq m r
  have ht := e631ii_summable b l q hq m (r+1)
  have hdiff : e631iiH b l q m r - e631iiH b l q m (r+1) =
      (l*q^(r+1))*e631iiH b l q (m+1) (r+2) := by
    unfold e631iiH
    rw [← hs.tsum_sub ht, (hs.sub ht).tsum_eq_zero_add]
    have hz : e631iiTerm b l q m r 0 - e631iiTerm b l q m (r+1) 0 = 0 := by
      simp [e631iiTerm]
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
    simp only [e631iiTerm,hidx,hpow1,hpow2,pow_succ l,Upstream.finiteQPoch_succ]
    field_simp [hD,hf] <;> ring
  linear_combination hdiff

private abbrev e631iiu (b l q : ℂ) (n : ℕ) := l*q^n
private def e631iid (b q : ℂ) (n : ℕ) : ℂ :=
  if n=0 then 1 else 1+b*q^n

private def e631iiT (b l q : ℂ) (n : ℕ) : ℂ := e631iiH b l q (n-1) n

private theorem e631iiT_rec (b l q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    e631iiT b l q n = e631iid b q n*e631iiT b l q (n+1) +
      e631iiu b l q (n+1)*e631iiT b l q (n+2) := by
  cases n with
  | zero =>
    simpa [e631iiT,e631iid,e631iiu] using e631iiH_lshift b l q hq 0 0
  | succ m =>
    have h1 := e631iiH_bshift b l q hq m (m+1)
    have h2 := e631iiH_lshift b l q hq (m+1) (m+1)
    simp only [e631iiT,e631iid,e631iiu,Nat.succ_ne_zero,if_false,
      Nat.add_sub_cancel, Nat.succ_sub_one]
    linear_combination h1 + h2

private theorem e631iiT_lim (b l q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (e631iiT b l q) atTop (𝓝 1) := by
  obtain ⟨K,hK0,hK⟩ := e631iiW_bound b q hq
  have hs : Summable (Entry_1_6_1.squareTerm l q) :=
    Entry_1_6_1.squareTerm_summable l q hq
  let g : ℕ → ℂ := fun k => if k=0 then 1 else 0
  have hg : HasSum g 1 := hasSum_ite_eq (0:ℕ) (1:ℂ)
  have hlim (k : ℕ) :
      Tendsto (fun n : ℕ => e631iiTerm b l q ((n-1)) n k) atTop (𝓝 (g k)) := by
    have hidx : Tendsto (fun n : ℕ => (n-1)+k) atTop atTop :=
      tendsto_atTop_atTop.2 fun B => ⟨B+1,fun n hn => by omega⟩
    have hw : Tendsto (fun n : ℕ => e631iiW b q ((n-1)+k)) atTop (𝓝 1) :=
      (e631iiW_lim b q hq).comp hidx
    by_cases hk : k=0
    · subst k
      have heq : (fun n : ℕ => e631iiTerm b l q ((n-1)) n 0) =
          (fun n : ℕ => e631iiW b q ((n-1)+0)) := by
        funext n
        simp [e631iiTerm,Upstream.finiteQPoch_zero]
      rw [heq]
      change Tendsto (fun n : ℕ => e631iiW b q ((n-1)+0)) atTop (𝓝 1)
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
        (fun n : ℕ => l^k*q^(k*k+n*k)*e631iiW b q ((n-1)+k) /
          Upstream.finiteQPoch q q k) atTop
        (𝓝 ((l^k*0)*1 / Upstream.finiteQPoch q q k)) at h
      simp only [g,if_neg hk]
      change Tendsto
        (fun n : ℕ => l^k*q^(k*k+n*k)*e631iiW b q ((n-1)+k) /
          Upstream.finiteQPoch q q k) atTop (𝓝 0)
      simpa only [mul_zero,zero_mul,zero_div] using h
  have hh := tendsto_tsum_of_dominated_convergence (hs.norm.mul_left K)
    hlim (Filter.Eventually.of_forall fun n k =>
      e631iiTerm_bound b l q hq K hK0 hK ((n-1)) n k)
  rw [hg.tsum_eq] at hh
  change Tendsto (fun n : ℕ => ∑' k : ℕ, e631iiTerm b l q ((n-1)) n k)
    atTop (𝓝 1)
  exact hh

-- Both families of partial numerators have a summable geometric majorant.
private theorem e631iiu_summable (b l q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ‖e631iiu b l q (n+1)‖) := by
  simpa [e631iiu,norm_mul,norm_pow,pow_succ,mul_assoc,mul_comm,mul_left_comm] using
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (‖l‖*‖q‖))

private abbrev e631iiS (b l q : ℂ) (n : ℕ) :=
  ch6Continuants (e631iiu b l q) (e631iid b q) n

private theorem e631iiS_step (b l q : ℂ) (n : ℕ) :
    e631iiS b l q (n+1) =
      (((e631iiS b l q n).1.2,
        e631iid b q (n+1)*(e631iiS b l q n).1.2+e631iiu b l q (n+1)*(e631iiS b l q n).1.1),
       ((e631iiS b l q n).2.2,
        e631iid b q (n+1)*(e631iiS b l q n).2.2+e631iiu b l q (n+1)*(e631iiS b l q n).2.1)) := by
  change ch6Continuants (e631iiu b l q) (e631iid b q) (n+1) = _
  rw [ch6Continuants]

private theorem e631ii_invariants (b l q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    ((e631iiS b l q n).1.2*e631iiT b l q (n+1) +
      (e631iiS b l q n).1.1*(e631iiu b l q (n+1)*e631iiT b l q (n+2)) =
        e631iiT b l q 0) ∧
    ((e631iiS b l q n).2.2*e631iiT b l q (n+1) +
      (e631iiS b l q n).2.1*(e631iiu b l q (n+1)*e631iiT b l q (n+2)) =
        e631iiT b l q 1) := by
  induction n with
  | zero =>
    constructor
    · simpa [e631iiS,ch6Continuants,e631iid] using (e631iiT_rec b l q hq 0).symm
    · simp [e631iiS,ch6Continuants,e631iid]
  | succ n ih =>
    rw [e631iiS_step]
    simp only [Prod.fst,Prod.snd]
    constructor
    · calc
        _ = (e631iiS b l q n).1.2*e631iiT b l q (n+1) +
              (e631iiS b l q n).1.1*(e631iiu b l q (n+1)*e631iiT b l q (n+2)) := by
                rw [e631iiT_rec b l q hq (n+1)]
                ring
        _ = _ := ih.1
    · calc
        _ = (e631iiS b l q n).2.2*e631iiT b l q (n+1) +
              (e631iiS b l q n).2.1*(e631iiu b l q (n+1)*e631iiT b l q (n+2)) := by
                rw [e631iiT_rec b l q hq (n+1)]
                ring
        _ = _ := ih.2

private def e631iiM (b l q : ℂ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, (1+(‖b‖+‖l‖)*‖q‖^(j+1))

private theorem e631iiM_nonneg (b l q : ℂ) (n : ℕ) : 0≤e631iiM b l q n := by
  unfold e631iiM
  exact Finset.prod_nonneg fun j _ => by positivity

private theorem e631iiS_bound (b l q : ℂ) (n : ℕ) :
    ‖(e631iiS b l q n).1.1‖ ≤ e631iiM b l q n ∧
    ‖(e631iiS b l q n).1.2‖ ≤ e631iiM b l q n ∧
    ‖(e631iiS b l q n).2.1‖ ≤ e631iiM b l q n ∧
    ‖(e631iiS b l q n).2.2‖ ≤ e631iiM b l q n := by
  induction n with
  | zero => simp [e631iiS,ch6Continuants,e631iiM,e631iid]
  | succ n ih =>
    have hm : e631iiM b l q n ≤ e631iiM b l q (n+1) := by
      simp only [e631iiM,Finset.prod_range_succ]
      change e631iiM b l q n ≤ e631iiM b l q n * _
      nlinarith [mul_nonneg (e631iiM_nonneg b l q n)
        (show 0≤(‖b‖+‖l‖)*‖q‖^(n+1) by positivity)]
    have hd : ‖e631iid b q (n+1)‖ ≤ 1+‖b‖*‖q‖^(n+1) := by
      simpa [e631iid,norm_mul,norm_pow] using norm_add_le (1:ℂ) (b*q^(n+1))
    have hadd (x y : ℂ) (hx : ‖x‖ ≤ e631iiM b l q n) (hy : ‖y‖ ≤ e631iiM b l q n) :
        ‖e631iid b q (n+1)*x+e631iiu b l q (n+1)*y‖ ≤ e631iiM b l q (n+1) := by
      calc
        _ ≤ ‖e631iid b q (n+1)‖*‖x‖+‖e631iiu b l q (n+1)‖*‖y‖ := by
          simpa only [norm_mul] using norm_add_le (e631iid b q (n+1)*x) (e631iiu b l q (n+1)*y)
        _ ≤ (1+‖b‖*‖q‖^(n+1))*e631iiM b l q n+
            (‖l‖*‖q‖^(n+1))*e631iiM b l q n := by
          apply add_le_add
          · exact mul_le_mul hd hx (norm_nonneg _) (by positivity)
          · rw [e631iiu,norm_mul,norm_pow]
            exact mul_le_mul_of_nonneg_left hy (by positivity)
        _ = _ := by
          have hstep : e631iiM b l q (n+1) =
              e631iiM b l q n * (1+(‖b‖+‖l‖)*‖q‖^(n+1)) := by
            simp only [e631iiM,Finset.prod_range_succ]
          rw [hstep]
          ring
    rw [e631iiS_step]
    exact ⟨ih.2.1.trans hm,hadd _ _ ih.2.1 ih.1,ih.2.2.2.trans hm,
      hadd _ _ ih.2.2.2 ih.2.2.1⟩

private theorem e631iiM_bound (b l q : ℂ) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0≤C ∧ ∀ n, e631iiM b l q n ≤ C := by
  have hs : Summable (fun n : ℕ => ‖(‖b‖+‖l‖)*‖q‖^(n+1)‖) := by
    have hs' : Summable (fun n : ℕ => (‖b‖+‖l‖)*‖q‖^(n+1)) := by
      simpa [pow_succ,mul_assoc,mul_comm,mul_left_comm] using
        ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ((‖b‖+‖l‖)*‖q‖))
    exact hs'.norm
  have hm : Tendsto (e631iiM b l q) atTop
      (𝓝 (∏' j : ℕ, (1+(‖b‖+‖l‖)*‖q‖^(j+1)))) :=
    (multipliable_one_add_of_summable hs).tendsto_prod_tprod_nat
  obtain ⟨C,hC⟩ := (Metric.isBounded_range_of_tendsto (e631iiM b l q) hm).exists_norm_le
  have hh (n : ℕ) : e631iiM b l q n ≤ C := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (e631iiM_nonneg b l q n)] using hC _ ⟨n,rfl⟩
  exact ⟨C,(e631iiM_nonneg b l q 0).trans (hh 0),hh⟩

private theorem e631ii_extract (b l q : ℂ) (hq : ‖q‖ < 1)
    (a p : ℕ → ℂ) (z : ℂ) (C : ℝ) (hC0 : 0≤C) (hC : ∀ n, ‖p n‖≤C)
    (hinv : ∀ n, a n*e631iiT b l q (n+1) +
      p n*(e631iiu b l q (n+1)*e631iiT b l q (n+2))=z) :
    Tendsto a atTop (𝓝 z) := by
  have ht := e631iiT_lim b l q hq
  obtain ⟨K,hK⟩ := (Metric.isBounded_range_of_tendsto (e631iiT b l q) ht).exists_norm_le
  have hK0 : 0≤K := (norm_nonneg _).trans (hK _ ⟨0,rfl⟩)
  have hK' (n : ℕ) : ‖e631iiT b l q n‖≤K := hK _ ⟨n,rfl⟩
  have hu := (e631iiu_summable b l q hq).tendsto_atTop_zero
  have herr : Tendsto (fun n : ℕ => p n*(e631iiu b l q (n+1)*e631iiT b l q (n+2))) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero,norm_mul]
    have hbound : Tendsto (fun n : ℕ => (C*K)*‖e631iiu b l q (n+1)‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using hu.const_mul (C*K)
    apply squeeze_zero' (Filter.Eventually.of_forall fun _ => by positivity) ?_ hbound
    apply Filter.Eventually.of_forall
    intro n
    calc
      ‖p n‖ * (‖l‖ * ‖q^(n+1)‖ * ‖e631iiT b l q (n+2)‖) ≤
          C*(‖l‖ * ‖q^(n+1)‖*K) :=
        mul_le_mul (hC n) (mul_le_mul_of_nonneg_left (hK' (n+2)) (by positivity))
          (by positivity) hC0
      _ = (C*K)*‖e631iiu b l q (n+1)‖ := by
        simp only [e631iiu,norm_mul]
        ring
  have hprod : Tendsto (fun n : ℕ => a n*e631iiT b l q (n+1)) atTop (𝓝 z) := by
    have h := (tendsto_const_nhds (x:=z)).sub herr
    rw [sub_zero] at h
    apply h.congr
    intro n
    change z - p n*(e631iiu b l q (n+1)*e631iiT b l q (n+2)) =
      a n*e631iiT b l q (n+1)
    linear_combination -(hinv n)
  have ht1 : Tendsto (fun n : ℕ => e631iiT b l q (n+1)) atTop (𝓝 1) :=
    ht.comp (tendsto_atTop_atTop.2 fun N => ⟨N,fun n hn => by omega⟩)
  have hd := hprod.div ht1 (one_ne_zero : (1:ℂ)≠0)
  rw [div_one] at hd
  refine Filter.Tendsto.congr' ?_ hd
  filter_upwards [ht1.eventually_ne (one_ne_zero : (1:ℂ)≠0)] with n hn
  change a n*e631iiT b l q (n+1)/e631iiT b l q (n+1)=a n
  field_simp [hn]

-- Bridge the generated finite product to the audited upstream product.
private theorem e631ii_qPoch (a q : ℂ) (n : ℕ) :
    qPoch a q n = Upstream.finiteQPoch a q n := by
  unfold qPoch
  exact (finiteQPoch_eq_prod_range a q n).symm

private theorem e631ii_back_succ (n : ℕ) :
    Entry_1_6_1.backwardTriangular (n+1) =
      Entry_1_6_1.backwardTriangular n+n := by
  have ha := Entry_1_6_1.backwardTriangular_add n
  have hb := Entry_1_6_1.backwardTriangular_add (n+1)
  have hc := RNotesQseries.triangular_succ n
  change RNotesQseries.triangular (n+1) =
    RNotesQseries.triangular n+(n+1) at hc
  omega

private theorem e631ii_product (l q : ℂ) (n : ℕ) :
    (∏ k ∈ Finset.range n, (l*q^k)) =
      l^n*q^Entry_1_6_1.backwardTriangular n := by
  induction n with
  | zero => simp [Entry_1_6_1.backwardTriangular]
  | succ n ih =>
    rw [Finset.prod_range_succ,ih,e631ii_back_succ,
      pow_add q (Entry_1_6_1.backwardTriangular n) n,pow_succ l]
    ring

private theorem e631ii_numerator (l q : ℂ) (n : ℕ) :
    (∏ k ∈ Finset.range n, ((0:ℂ)+l*q^k)) * q^(n*(n+1)/2) =
      l^n*q^(n*n) := by
  have ha := Entry_1_6_1.backwardTriangular_add n
  have hb := RNotesQseries.two_mul_triangular n
  change Entry_1_6_1.backwardTriangular n+n = n*(n+1)/2 at ha
  change 2*(n*(n+1)/2)=n*(n+1) at hb
  have hc : n*(n+1)=n*n+n := by ring
  have he : Entry_1_6_1.backwardTriangular n+n*(n+1)/2=n*n := by
    omega
  simp only [zero_add,e631ii_product]
  calc
    _ = l^n*(q^Entry_1_6_1.backwardTriangular n*q^(n*(n+1)/2)) := by ring
    _ = _ := by rw [← pow_add,he]

private theorem e631ii_term_original (b l q : ℂ) (hq : ‖q‖ < 1)
    (hb : ∀ k : ℕ, 1+b*q^(k+1) ≠ 0) (r k : ℕ) :
    e631iiTerm b l q 0 r k =
      e631iiW b q 0 * ch6Term 0 b (l*q^r) q k := by
  have hw : e631iiW b q 0 = Upstream.finiteQPoch (-b*q) q k*e631iiW b q k := by
    unfold e631iiW
    rw [pow_zero,mul_one]
    exact qPochhammerInfinity_eq_finite_mul_shift (-b*q) q hq k
  have hD := finiteEulerPochhammer_ne_zero q hq k
  have hB := e631iiB_ne b q hb k
  unfold e631iiTerm ch6Term
  simp only [Nat.zero_add]
  rw [e631ii_numerator (l*q^r) q k, e631ii_qPoch q q k,
    e631ii_qPoch (-b*q) q k, hw,
    mul_pow l (q^r) k,← pow_mul q r k,pow_add q (k*k) (r*k)]
  have hB' : Upstream.finiteQPoch (-(q*b)) q k ≠ 0 := by
    rw [show -(q*b) = -b*q by ring]
    exact hB
  field_simp [hD,hB] <;> ring <;>
    simp only [mul_assoc, mul_inv_cancel₀ hB', mul_one]

private theorem e631ii_original_summable (b l q : ℂ) (hq : ‖q‖ < 1)
    (hb : ∀ k : ℕ, 1+b*q^(k+1) ≠ 0) (r : ℕ) :
    Summable (ch6Term 0 b (l*q^r) q) := by
  have hW := e631iiW_ne b q hq hb
  have hs := (e631ii_summable b l q hq 0 r).mul_left (e631iiW b q 0)⁻¹
  apply hs.congr
  intro k
  change (e631iiW b q 0)⁻¹*e631iiTerm b l q 0 r k =
    ch6Term 0 b (l*q^r) q k
  rw [e631ii_term_original b l q hq hb r k,← mul_assoc,inv_mul_cancel₀ hW,one_mul]

private theorem e631iiH_original (b l q : ℂ) (hq : ‖q‖ < 1)
    (hb : ∀ k : ℕ, 1+b*q^(k+1) ≠ 0) (r : ℕ) :
    e631iiH b l q 0 r = e631iiW b q 0 * ch6G 0 b (l*q^r) q := by
  unfold e631iiH ch6G
  rw [← tsum_mul_left]
  exact tsum_congr (e631ii_term_original b l q hq hb r)

end

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes RNotes.PartII.Chapter01
open Filter
open scoped BigOperators Topology
theorem RamanujanLostNotebook.PartI.entry_6_3_1_ii (b l q : ℂ) (hq : ‖q‖ < 1) (hb : ∀ k : ℕ, 1 + b * q ^ (k + 1) ≠ 0) (hG : ch6G 0 b l q ≠ 0) (hreg : ch6RegularCF ((fun n => l * q ^ n)) (fun n => if n = 0 then 1 else 1 + b * q ^ n)) :
    Summable (ch6Term 0 b l q) ∧
    Summable (ch6Term 0 b (l * q) q) ∧
    ch6HasCF true 1 ((fun n => l * q ^ n)) (fun n => if n = 0 then 1 else 1 + b * q ^ n) (ch6G 0 b (l * q) q / ch6G 0 b l q) := by
  have hsum0 : Summable (ch6Term 0 b l q) := by
    simpa only [pow_zero,mul_one] using e631ii_original_summable b l q hq hb 0
  have hsum1 : Summable (ch6Term 0 b (l*q) q) := by
    simpa only [pow_one] using e631ii_original_summable b l q hq hb 1
  refine ⟨hsum0,hsum1,?_⟩
  have hW := e631iiW_ne b q hq hb
  have hT0 : e631iiT b l q 0 = e631iiW b q 0*ch6G 0 b l q := by
    change e631iiH b l q 0 0 = _
    simpa only [pow_zero,mul_one] using e631iiH_original b l q hq hb 0
  have hT1 : e631iiT b l q 1 = e631iiW b q 0*ch6G 0 b (l*q) q := by
    change e631iiH b l q 0 1 = _
    simpa only [pow_one] using e631iiH_original b l q hq hb 1
  have hne : e631iiT b l q 0 ≠ 0 := by
    rw [hT0]
    exact mul_ne_zero hW hG
  obtain ⟨C,hC0,hC⟩ := e631iiM_bound b l q hq
  have ha : Tendsto (fun n : ℕ => (e631iiS b l q n).1.2) atTop (𝓝 (e631iiT b l q 0)) :=
    e631ii_extract b l q hq (fun n => (e631iiS b l q n).1.2) (fun n => (e631iiS b l q n).1.1)
      (e631iiT b l q 0) C hC0 (fun n => (e631iiS_bound b l q n).1.trans (hC n))
      (fun n => (e631ii_invariants b l q hq n).1)
  have hd : Tendsto (fun n : ℕ => (e631iiS b l q n).2.2) atTop (𝓝 (e631iiT b l q 1)) :=
    e631ii_extract b l q hq (fun n => (e631iiS b l q n).2.2) (fun n => (e631iiS b l q n).2.1)
      (e631iiT b l q 1) C hC0 (fun n => (e631iiS_bound b l q n).2.2.1.trans (hC n))
      (fun n => (e631ii_invariants b l q hq n).2)
  have hratio : e631iiT b l q 1 / e631iiT b l q 0 =
      ch6G 0 b (l*q) q / ch6G 0 b l q := by
    rw [hT0,hT1]
    field_simp [hW,hG] <;> ring
  have hlim := hd.div ha hne
  rw [hratio] at hlim
  unfold ch6HasCF
  simp only [if_true,one_mul]
  constructor
  · exact ha.eventually_ne hne
  · change Tendsto (fun n : ℕ => (e631iiS b l q n).2.2/(e631iiS b l q n).1.2)
      atTop (𝓝 (ch6G 0 b (l*q) q / ch6G 0 b l q))
    exact hlim

/-- Continuants for `d₀ + u₁/d₁ + ⋯` with `uₙ = l q^n` and
`dₙ = 1 + b q^n` for `n ≥ 1`: both numerator and denominator continuants
converge to multiples of the two `ch6G` values, with a common nonzero factor.
This is the public export of the private convergence argument above. -/
theorem ch6_continuants_tendsto (b l q : ℂ) (hq : ‖q‖ < 1)
    (hb : ∀ k : ℕ, 1 + b * q ^ (k + 1) ≠ 0) :
    ∃ W : ℂ, W ≠ 0 ∧ (∀ r : ℕ, Summable (ch6Term 0 b (l * q ^ r) q)) ∧
      Tendsto (fun n => (ch6Continuants (fun n => l * q ^ n)
          (fun n => if n = 0 then 1 else 1 + b * q ^ n) n).1.2) atTop
          (𝓝 (W * ch6G 0 b l q)) ∧
      Tendsto (fun n => (ch6Continuants (fun n => l * q ^ n)
          (fun n => if n = 0 then 1 else 1 + b * q ^ n) n).2.2) atTop
          (𝓝 (W * ch6G 0 b (l * q) q)) := by
  obtain ⟨C,hC0,hC⟩ := e631iiM_bound b l q hq
  have hT0 : e631iiT b l q 0 = e631iiW b q 0 * ch6G 0 b l q := by
    change e631iiH b l q 0 0 = _
    simpa only [pow_zero,mul_one] using e631iiH_original b l q hq hb 0
  have hT1 : e631iiT b l q 1 = e631iiW b q 0 * ch6G 0 b (l * q) q := by
    change e631iiH b l q 0 1 = _
    simpa only [pow_one] using e631iiH_original b l q hq hb 1
  have ha : Tendsto (fun n : ℕ => (e631iiS b l q n).1.2) atTop (𝓝 (e631iiT b l q 0)) :=
    e631ii_extract b l q hq (fun n => (e631iiS b l q n).1.2) (fun n => (e631iiS b l q n).1.1)
      (e631iiT b l q 0) C hC0 (fun n => (e631iiS_bound b l q n).1.trans (hC n))
      (fun n => (e631ii_invariants b l q hq n).1)
  have hd : Tendsto (fun n : ℕ => (e631iiS b l q n).2.2) atTop (𝓝 (e631iiT b l q 1)) :=
    e631ii_extract b l q hq (fun n => (e631iiS b l q n).2.2) (fun n => (e631iiS b l q n).2.1)
      (e631iiT b l q 1) C hC0 (fun n => (e631iiS_bound b l q n).2.2.1.trans (hC n))
      (fun n => (e631ii_invariants b l q hq n).2)
  refine ⟨e631iiW b q 0, e631iiW_ne b q hq hb,
    fun r => e631ii_original_summable b l q hq hb r, ?_, ?_⟩
  · rw [hT0] at ha
    change Tendsto (fun n : ℕ => (ch6Continuants (fun n => l * q ^ n)
      (fun n => if n = 0 then 1 else 1 + b * q ^ n) n).1.2) atTop
      (𝓝 (e631iiW b q 0 * ch6G 0 b l q)) at ha
    exact ha
  · rw [hT1] at hd
    change Tendsto (fun n : ℕ => (ch6Continuants (fun n => l * q ^ n)
      (fun n => if n = 0 then 1 else 1 + b * q ^ n) n).2.2) atTop
      (𝓝 (e631iiW b q 0 * ch6G 0 b (l * q) q)) at hd
    exact hd

/-- The `a = 0` term of `ch6G`, in product form. -/
theorem ch6Term_zero (b l q : ℂ) (j : ℕ) :
    ch6Term 0 b l q j = l^j * q^(j^2) / (qPoch q q j * qPoch (-b*q) q j) := by
  unfold ch6Term
  rw [show j^2 = j*j by ring]
  rw [e631ii_numerator l q j]

/-- The tail limit `ch6G 0 b (l q^m) q → 1` as `m → ∞`. -/
theorem ch6G_tail_tendsto (b l q : ℂ) (hq : ‖q‖ < 1)
    (hb : ∀ k : ℕ, 1 + b * q ^ (k + 1) ≠ 0) :
    Tendsto (fun m : ℕ => ch6G 0 b (l * q ^ m) q) atTop (𝓝 1) := by
  have hW := e631iiW_ne b q hq hb
  have hlim : Tendsto (fun m : ℕ => e631iiH b l q 0 m) atTop (𝓝 (e631iiW b q 0)) := by
    obtain ⟨K,hK0,hK⟩ := e631iiW_bound b q hq
    have hs : Summable (Entry_1_6_1.squareTerm l q) :=
      Entry_1_6_1.squareTerm_summable l q hq
    let g : ℕ → ℂ := fun k => if k=0 then e631iiW b q 0 else 0
    have hg : HasSum g (e631iiW b q 0) := by
      simpa [g] using hasSum_ite_eq (0:ℕ) (e631iiW b q 0)
    have hlimk (k : ℕ) :
        Tendsto (fun m : ℕ => e631iiTerm b l q 0 m k) atTop (𝓝 (g k)) := by
      by_cases hk : k = 0
      · subst k
        have heq : (fun m : ℕ => e631iiTerm b l q 0 m 0) =
            (fun _ : ℕ => e631iiW b q 0) := by
          funext m
          simp [e631iiTerm, Upstream.finiteQPoch_zero, e631iiW]
        rw [heq]
        simpa [g] using tendsto_const_nhds
      · have hidx' : Tendsto (fun m : ℕ => k*k + m*k) atTop atTop := by
          refine tendsto_atTop_atTop.2 (fun B => ⟨B, fun m hm => ?_⟩)
          have hh := Nat.mul_le_mul_left m (show 1 ≤ k by omega)
          rw [mul_one] at hh
          omega
        have hp : Tendsto (fun m : ℕ => q^(k*k + m*k)) atTop (𝓝 0) :=
          (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp hidx'
        have h := (((tendsto_const_nhds (x:=l^k)).mul hp).mul
            (tendsto_const_nhds (x:=e631iiW b q k))).div_const (Upstream.finiteQPoch q q k)
        simp only [g, if_neg hk]
        simpa only [e631iiTerm, Nat.zero_add, mul_zero, zero_mul, zero_div] using h
    have hh := tendsto_tsum_of_dominated_convergence (hs.norm.mul_left K)
      hlimk (Filter.Eventually.of_forall fun m k =>
        e631iiTerm_bound b l q hq K hK0 hK 0 m k)
    rw [hg.tsum_eq] at hh
    change Tendsto (fun m : ℕ => ∑' k : ℕ, e631iiTerm b l q 0 m k)
      atTop (𝓝 (e631iiW b q 0)) at hh
    exact hh
  have h := hlim.const_mul (e631iiW b q 0)⁻¹
  rw [show (e631iiW b q 0)⁻¹ * e631iiW b q 0 = 1 by
    exact inv_mul_cancel₀ hW] at h
  refine Filter.Tendsto.congr' ?_ h
  filter_upwards with m
  rw [e631iiH_original b l q hq hb m, ← mul_assoc, inv_mul_cancel₀ hW, one_mul]


end


set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_6_2_5`

Title: Confluent product-series transformation.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Entry 6.2.5, p. 151, eq. (6.2.28).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
open Filter Topology
open RNotes.PartII.Chapter01.Entry_1_6_1

private theorem e625_qPoch_eq (a q : ℂ) (n : ℕ) :
    qPoch a q n = RNotes.Upstream.finiteQPoch a q n := by
  rw [RNotes.finiteQPoch_eq_prod_range]
  rfl

private theorem e625_qPochInf_eq (a q : ℂ) :
    qPochInf a q = RNotes.qPochhammerInfinity a q := rfl

private theorem e625_qPoch_succ (q : ℂ) (n : ℕ) :
    qPoch q q (n + 1) = qPoch q q n * (1 - q ^ (n + 1)) := by
  unfold qPoch
  rw [Finset.prod_range_succ]
  congr 1
  rw [show q * q ^ n = q ^ (n + 1) by rw [pow_succ']]

private theorem e625_S_eq (a b q : ℂ) (n : ℕ) :
    b ^ n * q ^ (n ^ 2) / (qPoch q q n * qPoch (a * q) q n)
      = literalLeftTerm a b q n := by
  unfold literalLeftTerm
  rw [e625_qPoch_eq, e625_qPoch_eq]

private theorem e625_R_eq (a b q : ℂ) (n : ℕ) :
    (-1 : ℂ) ^ n * (∏ k ∈ Finset.range n, (a - b * q ^ k)) *
        q ^ (n * (n + 1) / 2) / qPoch q q n
      = correctedRightTerm a b q n := by
  unfold correctedRightTerm affinePochhammer
  rw [e625_qPoch_eq]
  rfl

private theorem e625_R_succ (a b q : ℂ) (n : ℕ)
    (hqden : qPoch q q n ≠ 0) (h1mq : 1 - q ^ (n + 1) ≠ 0) :
    (-1 : ℂ) ^ (n + 1) * (∏ k ∈ Finset.range (n + 1), (a - b * q ^ k)) *
        q ^ ((n + 1) * ((n + 1) + 1) / 2) / qPoch q q (n + 1)
      = ((-1 : ℂ) ^ n * (∏ k ∈ Finset.range n, (a - b * q ^ k)) *
        q ^ (n * (n + 1) / 2) / qPoch q q n) *
        (-(a - b * q ^ n) * q ^ (n + 1) / (1 - q ^ (n + 1))) := by
  rw [Finset.prod_range_succ, e625_qPoch_succ,
    show (n + 1) * ((n + 1) + 1) / 2 = n * (n + 1) / 2 + (n + 1) from
      RNotesQseries.triangular_succ n, pow_add]
  field_simp [hqden, h1mq]
  ring

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open Filter Topology
open RNotes.PartII.Chapter01.Entry_1_6_1
theorem solution (a b q : ℂ) (hq : ‖q‖ < 1)
    (hden : ∀ k : ℕ, 1 - a * q ^ (k + 1) ≠ 0) :
    Summable (fun n : ℕ =>
      b ^ n * q ^ (n ^ 2) / (qPoch q q n * qPoch (a * q) q n)) ∧
    HasSum (fun n : ℕ =>
      (-1 : ℂ) ^ n *
        (∏ k ∈ Finset.range n, (a - b * q ^ k)) *
        q ^ (n * (n + 1) / 2) / qPoch q q n)
      (qPochInf (a * q) q * ∑' n : ℕ,
        b ^ n * q ^ (n ^ 2) / (qPoch q q n * qPoch (a * q) q n)) := by
  have hqden : ∀ n : ℕ, qPoch q q n ≠ 0 := by
    intro n
    unfold qPoch
    apply Finset.prod_ne_zero_iff.mpr
    intro k hk
    apply sub_ne_zero.mpr
    intro h
    have h' : q ^ (k + 1) = 1 := by
      rw [pow_succ']
      exact h.symm
    have hnorm : ‖q ^ (k + 1)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    rw [h', norm_one] at hnorm
    exact (lt_irrefl 1) hnorm
  have h1mq : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0 := by
    intro n
    apply sub_ne_zero.mpr
    intro h
    have h' : q ^ (n + 1) = 1 := h.symm
    have hnorm : ‖q ^ (n + 1)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    rw [h', norm_one] at hnorm
    exact (lt_irrefl 1) hnorm
  have hden' : DenominatorAdmissible a q := by
    intro n
    apply RNotes.finiteQPoch_ne_zero_of_factors
    intro k
    simp only [RNotes.qPochhammerFactor]
    convert hden k using 1
    rw [pow_succ']
    ring
  have hsumS : Summable (fun n : ℕ =>
      b ^ n * q ^ (n ^ 2) / (qPoch q q n * qPoch (a * q) q n)) := by
    have hb : ∀ k : ℕ, 1 + (-a) * q ^ (k + 1) ≠ 0 := by
      intro k
      have h := hden k
      convert h using 1
      ring
    have h := (lemma_6_2_2_i 0 (-a) b q hq hb).1
    convert h using 1
    ext n
    rw [ch6Term_zero]
    simp [e625_S_eq]
  have hsumR : Summable (fun n : ℕ =>
      (-1 : ℂ) ^ n * (∏ k ∈ Finset.range n, (a - b * q ^ k)) *
        q ^ (n * (n + 1) / 2) / qPoch q q n) := by
    have hqpow : Tendsto (fun n : ℕ => q ^ (n + 1)) atTop (nhds 0) := by
      have h := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).mul
        (tendsto_const_nhds (x := q))
      simpa [pow_succ] using h
    have hnumlim : Tendsto (fun n : ℕ => -(a - b * q ^ n)) atTop (nhds (-a)) := by
      have h1 : Tendsto (fun n : ℕ => b * q ^ n) atTop (nhds 0) := by
        simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq)
      have h2 : Tendsto (fun n : ℕ => a - b * q ^ n) atTop (nhds a) := by
        simpa using tendsto_const_nhds.sub h1
      simpa using h2.neg
    have hdenlim : Tendsto (fun n : ℕ => 1 - q ^ (n + 1)) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub hqpow
    have hnummul : Tendsto (fun n : ℕ => -(a - b * q ^ n) * q ^ (n + 1)) atTop (nhds 0) := by
      simpa using hnumlim.mul hqpow
    have hm : Tendsto (fun n : ℕ =>
        -(a - b * q ^ n) * q ^ (n + 1) / (1 - q ^ (n + 1))) atTop (nhds 0) := by
      have h := hnummul.div hdenlim (by norm_num)
      have hfun : ((fun n : ℕ => -(a - b * q ^ n) * q ^ (n + 1)) /
          fun n : ℕ => 1 - q ^ (n + 1)) =
          (fun n : ℕ => -(a - b * q ^ n) * q ^ (n + 1) / (1 - q ^ (n + 1))) := by
        funext n
        rfl
      rw [hfun] at h
      simpa using h
    have hev : ∀ᶠ n : ℕ in atTop,
        ‖(-(a - b * q ^ n) * q ^ (n + 1) / (1 - q ^ (n + 1)))‖ ≤ (1 / 2 : ℝ) :=
      hm.norm.eventually_le_const (by norm_num)
    apply summable_of_ratio_norm_eventually_le (r := (1 / 2 : ℝ)) (by norm_num)
    filter_upwards [hev] with n hn
    rw [e625_R_succ a b q n (hqden n) (h1mq n), norm_mul]
    calc
      ‖(-1 : ℂ) ^ n * (∏ k ∈ Finset.range n, (a - b * q ^ k)) *
          q ^ (n * (n + 1) / 2) / qPoch q q n‖ *
          ‖-(a - b * q ^ n) * q ^ (n + 1) / (1 - q ^ (n + 1))‖
          ≤ ‖(-1 : ℂ) ^ n * (∏ k ∈ Finset.range n, (a - b * q ^ k)) *
              q ^ (n * (n + 1) / 2) / qPoch q q n‖ * (1 / 2) :=
            mul_le_mul_of_nonneg_left hn (norm_nonneg _)
      _ = (1 / 2) * ‖(-1 : ℂ) ^ n * (∏ k ∈ Finset.range n, (a - b * q ^ k)) *
              q ^ (n * (n + 1) / 2) / qPoch q q n‖ := by ring
  refine ⟨hsumS, ?_⟩
  have hlit : literalLeftSeries a b q =
      ∑' n : ℕ, b ^ n * q ^ (n ^ 2) / (qPoch q q n * qPoch (a * q) q n) := by
    unfold literalLeftSeries
    exact tsum_congr (fun n => (e625_S_eq a b q n).symm)
  have hright : correctedRightSeries a b q =
      ∑' n : ℕ, (-1 : ℂ) ^ n * (∏ k ∈ Finset.range n, (a - b * q ^ k)) *
        q ^ (n * (n + 1) / 2) / qPoch q q n := by
    unfold correctedRightSeries
    exact tsum_congr (fun n => (e625_R_eq a b q n).symm)
  have hcorr := correctedIdentity a b q hq
  rw [correctedStatement] at hcorr
  have hprod := product_mul_literalLeftSeries a b q hq hden'
  have hmain : (∑' n : ℕ, (-1 : ℂ) ^ n * (∏ k ∈ Finset.range n, (a - b * q ^ k)) *
        q ^ (n * (n + 1) / 2) / qPoch q q n)
      = qPochInf (a * q) q *
        ∑' n : ℕ, b ^ n * q ^ (n ^ 2) / (qPoch q q n * qPoch (a * q) q n) := by
    rw [← hright, ← hcorr, ← hprod, hlit]
    rfl
  have h := hsumR.hasSum
  rwa [hmain] at h
