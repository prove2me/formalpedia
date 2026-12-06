-- Prove2me | Definitions.hex_dd.hex_68.Def_RNotes_PartI_Chapter12_Entry_12_3_1
-- name    : RNotes_PartI_Chapter12_Entry_12_3_1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T21:45:23.392542+00:00
-- url     : https://prove2.me/theorems/dd6805c5-f7ea-5543-aedb-765236e60bb6
-- title:
--   Lost Notebook formalization support module PartI.Chapter12.Entry_12_3_1
-- statement:
--   Support module `RNotes.PartI.Chapter12.Entry_12_3_1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 34 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter12.Entry_12_3_1 of the rnote repository at 10f18208.

import Definitions.hex_89.hex_9b.Def_RNotes_PartI_Chapter12_PFNotation
import Definitions.hex_55.hex_5c.Def_RNotes_Foundation_FiniteWatson
import Definitions.hex_80.hex_7b.Def_RNotes_PartII_Chapter01_Entry_1_7_3
import Definitions.hex_55.hex_92.Def_RNotes_PartII_Chapter01_Entry_1_6_6
import Definitions.hex_12.hex_85.Def_RNotes_PartII_Chapter01_Entry_1_5_3
import Mathlib.Analysis.Normed.Module.FiniteDimension

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 12.3.1 (lost notebook p. 8)

Printed page 265, one-based PDF page 268, display (12.3.1).

Verbatim: *If `ψ(q)` is Ramanujan's classical theta function defined in
(1.1.7) of Chapter 1, then*
```text
 ∑_{n=0}^{∞} (-q;q^2)_n q^{(n+1)^2} / (q;q^2)_{n+1}^2
   = 1/ψ(-q) · ∑_{n=0}^{∞} (-1)^n q^{2n^2+3n+1} / (1 - q^{2n+1}).
```
Hypothesis: `|q| < 1` (all denominators are then nonzero).

Numerical check (mpmath, 40 digits, 3 points): residuals `< 1e-40`.
Verdict: TRUE.
-/

namespace RNotes.PartI.Chapter12.Entry_12_3_1

open RNotes RNotes.PartI.Chapter12.PF


open Filter
open scoped BigOperators Topology
open RNotes.Foundation.FiniteWatson
open RNotes.Foundation.BaileyUnitPair
open RNotes.PartII.Chapter01

private theorem diskPow (q : ℂ) (hq : ‖q‖ < 1) (m : ℕ)
    (hm : m ≠ 0) : ‖q^m‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hm

private theorem oneSubNe (z : ℂ) (hz : ‖z‖ < 1) : 1-z ≠ 0 := by
  intro h
  have he : z = 1 := (sub_eq_zero.mp h).symm
  rw [he, norm_one] at hz
  exact (lt_irrefl 1) hz

private theorem mulPowDisk (a Q : ℂ) (ha : ‖a‖ < 1)
    (hQ : ‖Q‖ < 1) (n : ℕ) : ‖a*Q^n‖ < 1 := by
  rw [norm_mul, norm_pow]
  calc
    ‖a‖*‖Q‖^n ≤ ‖a‖*1 :=
      mul_le_mul_of_nonneg_left
        (pow_le_one₀ (norm_nonneg Q) hQ.le) (norm_nonneg a)
    _ = ‖a‖ := mul_one _
    _ < 1 := ha

private theorem eulerPrefixEq (Q : ℂ) (n : ℕ) :
    Upstream.finiteQPochhammer Q n = poch Q Q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change RNotesQseries.qPochhammer Q (n+1) =
      Upstream.finiteQPoch Q Q (n+1)
    rw [RNotesQseries.qPochhammer_succ, Upstream.finiteQPoch_succ,
      show RNotesQseries.qPochhammer Q n =
        Upstream.finiteQPoch Q Q n from ih, pow_succ']

private theorem prefixRatio (a Q : ℂ) (ha : ‖a‖ < 1)
    (hQ : ‖Q‖ < 1) (n : ℕ) :
    poch a Q n / poch (a*Q) Q n = (1-a)/(1-a*Q^n) := by
  have hb := finiteQPoch_ne_zero_of_norm_lt_one (a*Q) Q
    (by simpa only [pow_one] using mulPowDisk a Q ha hQ 1) hQ n
  have hx := oneSubNe (a*Q^n) (mulPowDisk a Q ha hQ n)
  have h := finiteQPoch_succ_head a Q n
  rw [Upstream.finiteQPoch_succ] at h
  exact (div_eq_div_iff hb hx).2 h

private noncomputable def x (q : ℂ) (k : ℕ) : ℂ := q*(q^2)^k

private theorem x_eq_pow (q : ℂ) (k : ℕ) : x q k = q^(2*k+1) := by
  unfold x
  rw [← pow_mul, ← pow_succ']

private theorem x_disk (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) :
    ‖x q k‖ < 1 :=
  mulPowDisk q (q^2) hq (diskPow q hq 2 (by decide)) k

private theorem x_ne_zero (q : ℂ) (hq0 : q ≠ 0) (k : ℕ) :
    x q k ≠ 0 :=
  mul_ne_zero hq0 (pow_ne_zero _ (pow_ne_zero 2 hq0))

private noncomputable def alpha (q : ℂ) (k : ℕ) : ℂ :=
  (1-q)^2/(1-q^2) * ((1+x q k)/(1-x q k)) *
    (-1 : ℂ)^k * q^(k^2+k)

private noncomputable def sourceTerm (q : ℂ) (n : ℕ) : ℂ :=
  poch (-q) (q^2) n * q^((n+1)^2) / poch q (q^2) (n+1)^2

private noncomputable def lambertTerm (q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ)^n * q^(2*n^2+3*n+1)/(1-q^(2*n+1))

/-! ## One finite Bailey transform, specialized before taking the limit -/

private theorem divParam (q : ℂ) (hq0 : q ≠ 0) :
    q^2*q^2/q = q^3 := by
  field_simp [hq0] <;> ring

private theorem balanceParam (q : ℂ) (hq0 : q ≠ 0) :
    q^2*q^2/(q*q) = q^2 := by
  field_simp [hq0] <;> ring

private theorem seedAlphaEq (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (k : ℕ) : watsonSeedAlpha (q^2) (q^2) q q k = alpha q k := by
  have hQ := diskPow q hq 2 (by decide)
  have h3 := diskPow q hq 3 (by decide)
  have hE := finiteEulerPochhammer_ne_zero (q^2) hQ k
  have hD := finiteQPoch_ne_zero_of_norm_lt_one (q^3) (q^2) h3 hQ k
  have h1Q := oneSubNe (q^2) hQ
  have hx := oneSubNe (x q k) (x_disk q hq k)
  have hr : poch q (q^2) k / poch (q^3) (q^2) k =
      (1-q)/(1-x q k) := by
    simpa only [x, show q*q^2=q^3 by ring] using
      prefixRatio q (q^2) hq hQ k
  have hr' : poch q (q^2) k =
      (1-q)*poch (q^3) (q^2) k/(1-x q k) := by
    have hh := (div_eq_div_iff hD hx).mp hr
    apply (eq_div_iff hx).2
    exact hh
  have hfac : 1-q^2*(q^2)^(2*k) = (1-x q k)*(1+x q k) := by
    rw [show 2*k=k*2 by omega, pow_mul (q^2) k 2]
    unfold x
    ring
  have hp : (q^2)^k*(q^2)^Nat.choose k 2 = q^(k^2+k) := by
    rw [← pow_add, ← pow_mul]
    congr 1
    have h := RNotesQseries.two_mul_triangular k
    change 2*(k*(k+1)/2)=k*(k+1) at h
    rw [forward_triangular_eq_choose_add] at h
    nlinarith
  change
    (poch q (q^2) k * poch q (q^2) k * (q^2*q^2/(q*q))^k /
      (poch (q^2*q^2/q) (q^2) k * poch (q^2*q^2/q) (q^2) k)) *
      (poch (q^2) (q^2) k * (1-q^2*(q^2)^(2*k)) *
        (-1 : ℂ)^k * (q^2)^Nat.choose k 2 /
          (poch (q^2) (q^2) k*(1-q^2))) = alpha q k
  rw [balanceParam q hq0, divParam q hq0, hr', hfac, alpha, ← hp]
  field_simp [hE,hD,h1Q,hx] <;> ring

private theorem seedBetaEq (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (n : ℕ) : watsonSeedBeta (q^2) (q^2) q q n =
      1/poch (q^3) (q^2) n^2 := by
  have hQ := diskPow q hq 2 (by decide)
  have h3 := diskPow q hq 3 (by decide)
  have hE := finiteEulerPochhammer_ne_zero (q^2) hQ n
  have hD := finiteQPoch_ne_zero_of_norm_lt_one (q^3) (q^2) h3 hQ n
  unfold watsonSeedBeta
  rw [balanceParam q hq0, divParam q hq0, eulerPrefixEq]
  field_simp [hE,hD] <;> ring

private theorem seedPair (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (n : ℕ) :
    (∑ k ∈ Finset.range (n+1),
      alpha q k / (poch (q^2) (q^2) (n-k) *
        poch (q^4) (q^2) (n+k))) = 1/poch (q^3) (q^2) n^2 := by
  have hQ := diskPow q hq 2 (by decide)
  have h3 := diskPow q hq 3 (by decide)
  have h4 := diskPow q hq 4 (by decide)
  have hQ0 := pow_ne_zero 2 hq0
  have hE (m : ℕ) := finiteEulerPochhammer_ne_zero (q^2) hQ m
  have hD (m : ℕ) := finiteQPoch_ne_zero_of_norm_lt_one (q^3) (q^2) h3 hQ m
  have hA (m : ℕ) := finiteQPoch_ne_zero_of_norm_lt_one (q^4) (q^2) h4 hQ m
  have hu : UnitPairRegular (q^2) (q^2) n := by
    refine ⟨oneSubNe _ hQ, ?_, ?_, ?_, ?_⟩
    · intro m hm _
      exact oneSubNe _ (diskPow (q^2) hQ m (by omega))
    · intro m _
      exact oneSubNe _ (mulPowDisk (q^2) (q^2) hQ hQ m)
    · intro m _
      exact hE m
    · intro m _
      simpa only [show q^2*q^2=q^4 by ring] using hA m
  have ht : RNotes.Foundation.FiniteBaileyTransform.TransformRegular
      (q^2) (q^2) q q n := by
    refine transformRegular_of_endpoints (q^2) (q^2) q q n
      hQ0 hQ0 hq0 hq0 (hE n) ?_ ?_ ?_ ?_ ?_ ?_
    · simpa only [show q^2*q^2=q^4 by ring] using hA (2*n+1)
    · exact finiteQPoch_ne_zero_of_norm_lt_one q (q^2) hq hQ n
    · exact finiteQPoch_ne_zero_of_norm_lt_one q (q^2) hq hQ n
    · simpa only [divParam q hq0] using hD n
    · simpa only [divParam q hq0] using hD n
    · simpa only [balanceParam q hq0] using hE (n+1)
  have hp := (watsonSeedPairUpTo (q^2) (q^2) q q n hu ht) n le_rfl
  change watsonSeedBeta (q^2) (q^2) q q n =
    Upstream.Bailey.Beta (q^2) (q^2)
      (watsonSeedAlpha (q^2) (q^2) q q) n at hp
  rw [Upstream.Bailey.beta_eq_sum, seedBetaEq q hq hq0] at hp
  calc
    _ = ∑ k ∈ Finset.range (n+1),
        Upstream.Bailey.Term (q^2) (q^2)
          (watsonSeedAlpha (q^2) (q^2) q q) n k := by
      apply Finset.sum_congr rfl
      intro k _
      change _ = watsonSeedAlpha (q^2) (q^2) q q k /
        (Upstream.finiteQPochhammer (q^2) (n-k) *
          poch (q^2*q^2) (q^2) (n+k))
      rw [eulerPrefixEq, seedAlphaEq q hq hq0, show q^2*q^2=q^4 by ring]
    _ = _ := hp.symm

/-! ## Absolute convergence of the limiting Bailey double kernel -/

private theorem alphaBound (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ‖alpha q k‖ ≤ C := by
  have hQ := diskPow q hq 2 (by decide)
  have hX : Tendsto (x q) atTop (𝓝 0) := by
    first | exact (tendsto_const_nhds (x := q)).mul (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hQ)
          | (have hsimpa_aux := (tendsto_const_nhds (x := q)).mul (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hQ); simp [x] at hsimpa_aux; exact hsimpa_aux)
          | (have hsimpa_aux := (tendsto_const_nhds (x := q)).mul (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hQ); simp [x] at hsimpa_aux ⊢; exact hsimpa_aux)
          | (delta x; simpa [x] using (tendsto_const_nhds (x := q)).mul (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hQ))
          | simpa [x] using (tendsto_const_nhds (x := q)).mul (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hQ)
  have hplus := (tendsto_const_nhds (x := (1:ℂ))).add hX
  have hminus := (tendsto_const_nhds (x := (1:ℂ))).sub hX
  have hr : Tendsto (fun k : ℕ => (1+x q k)/(1-x q k))
      atTop (𝓝 1) := by
    first | exact hplus.div hminus (by simp)
          | (have hsimpa_aux := hplus.div hminus (by simp); simp only [add_zero, sub_zero, div_one] at hsimpa_aux; exact hsimpa_aux)
          | (have hsimpa_aux := hplus.div hminus (by simp); simp only [add_zero, sub_zero, div_one] at hsimpa_aux ⊢; exact hsimpa_aux)
          | (delta add_zero; simpa only [add_zero, sub_zero, div_one] using hplus.div hminus (by simp))
          | (delta sub_zero; simpa only [add_zero, sub_zero, div_one] using hplus.div hminus (by simp))
          | (delta div_one; simpa only [add_zero, sub_zero, div_one] using hplus.div hminus (by simp))
          | simpa only [add_zero, sub_zero, div_one] using hplus.div hminus (by simp)
  obtain ⟨C,hC⟩ := (Metric.isBounded_range_of_tendsto _ hr).exists_norm_le
  have hc (k : ℕ) : ‖(1+x q k)/(1-x q k)‖ ≤ C :=
    hC _ ⟨k,rfl⟩
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hc 0)
  refine ⟨‖(1-q)^2/(1-q^2)‖*C, mul_nonneg (norm_nonneg _) hC0, ?_⟩
  intro k
  have hpow : ‖q‖^(k^2+k) ≤ 1 :=
    pow_le_one₀ (norm_nonneg q) hq.le
  have hbase : ‖(1-q)^2/(1-q^2)‖ * ‖(1+x q k)/(1-x q k)‖
      ≤ ‖(1-q)^2/(1-q^2)‖ * C :=
    mul_le_mul_of_nonneg_left (hc k) (norm_nonneg _)
  calc
    ‖alpha q k‖ =
        (‖(1-q)^2/(1-q^2)‖ * ‖(1+x q k)/(1-x q k)‖) *
          ‖q‖^(k^2+k) := by
      unfold alpha
      simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,mul_one]
    _ ≤ (‖(1-q)^2/(1-q^2)‖*C)*1 :=
      mul_le_mul hbase hpow (pow_nonneg (norm_nonneg q) _)
        (mul_nonneg (norm_nonneg _) hC0)
    _ = _ := mul_one _

private noncomputable def weight (q : ℂ) (n : ℕ) : ℂ :=
  poch (-q) (q^2) n * q^((n+1)^2)

private noncomputable def kernel (q : ℂ) (k s : ℕ) : ℂ :=
  alpha q k * weight q (k+s) /
    (poch (q^2) (q^2) s * poch (q^4) (q^2) (2*k+s))

private theorem kernelSummable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun p : ℕ × ℕ => kernel q p.1 p.2) := by
  have hQ := diskPow q hq 2 (by decide)
  have h4 := diskPow q hq 4 (by decide)
  obtain ⟨Ca,hCa0,hCa⟩ := alphaBound q hq
  obtain ⟨Cb,hCb⟩ := Entry_1_4_3.exists_finiteQPoch_norm_bound (-q) (q^2) hQ
  obtain ⟨C1,hC1⟩ := Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
    (q^2) (q^2) hQ (eulerPochhammerInfinity_ne_zero _ hQ)
  obtain ⟨C2,hC2⟩ := Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
    (q^4) (q^2) hQ (qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ h4 hQ)
  have hCb0 : 0 ≤ Cb := (norm_nonneg _).trans (hCb 0)
  have hC10 : 0 ≤ C1 := (norm_nonneg _).trans (hC1 0)
  have hC20 : 0 ≤ C2 := (norm_nonneg _).trans (hC2 0)
  have hg := summable_geometric_of_lt_one (norm_nonneg q) hq
  have hmaj : Summable (fun p : ℕ × ℕ =>
      (Ca*Cb*C1*C2)*(‖q‖^p.1 * ‖q‖^p.2)) :=
    (hg.mul_of_nonneg hg (fun n => pow_nonneg (norm_nonneg q) n)
      (fun n => pow_nonneg (norm_nonneg q) n)).mul_left _
  apply hmaj.of_norm_bounded
  rintro ⟨k,s⟩
  have hpow : ‖q‖^((k+s+1)^2) ≤ ‖q‖^k*‖q‖^s := by
    rw [← pow_add]
    apply pow_le_pow_of_le_one (norm_nonneg q) hq.le
    nlinarith
  rw [kernel,weight,div_eq_mul_inv,mul_inv]
  simp only [norm_mul,norm_pow]
  calc
    _ ≤ Ca*(Cb*(‖q‖^k*‖q‖^s))*(C1*C2) := by
      gcongr <;> first
        | exact hCa k
        | exact hCb (k+s)
        | exact hpow
        | exact hC1 s
        | exact hC2 (2*k+s)
    _ = _ := by ring

private theorem antidiagonalEq (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (n : ℕ) :
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, kernel q p.1 p.2) =
      (1-q)^2 * sourceTerm q n := by
  have hQ := diskPow q hq 2 (by decide)
  have h3 := diskPow q hq 3 (by decide)
  have hD := finiteQPoch_ne_zero_of_norm_lt_one (q^3) (q^2) h3 hQ n
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  calc
    _ = weight q n *
      (∑ k ∈ Finset.range (n+1), alpha q k /
        (poch (q^2) (q^2) (n-k)*poch (q^4) (q^2) (n+k))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hkn : k ≤ n := by simpa using hk
      change kernel q k (n-k) = _
      unfold kernel
      rw [show k+(n-k)=n by omega, show 2*k+(n-k)=n+k by omega]
      ring
    _ = weight q n*(1/poch (q^3) (q^2) n^2) := by
      rw [seedPair q hq hq0]
    _ = _ := by
      unfold weight sourceTerm
      simp only [poch]
      rw [finiteQPoch_succ_head q (q^2) n, show q*q^2=q^3 by ring]
      field_simp [oneSubNe q hq,hD] <;> ring

/-! ## Evaluate each infinite row by the proved limiting q-Gauss sum -/

private noncomputable def gaussB (q : ℂ) (k : ℕ) : ℂ := (x q k)^2

private theorem gaussParameter (q : ℂ) (k : ℕ) :
    gaussB q k * q^2 = q^4*(q^2)^(2*k) := by
  unfold gaussB x
  rw [mul_pow, ← pow_mul, Nat.mul_comm k 2]
  ring

private theorem rowPower (q : ℂ) (k s : ℕ) :
    q^((k+s+1)^2) = q^((k+1)^2) * (x q k)^s *
      (q^2)^RNotesQseries.triangular s := by
  rw [x_eq_pow, ← pow_mul q (2*k+1) s,
    ← pow_mul q 2 (RNotesQseries.triangular s), ← pow_add, ← pow_add]
  congr 1
  nlinarith [RNotesQseries.two_mul_triangular s]

private noncomputable def rowPrefactor (q : ℂ) (k : ℕ) : ℂ :=
  alpha q k * poch (-q) (q^2) k * q^((k+1)^2) /
    poch (q^4) (q^2) (2*k)

private theorem rowTermEq (q : ℂ) (hq0 : q ≠ 0) (k s : ℕ) :
    kernel q k s = rowPrefactor q k *
      Entry_1_3_2.literalTerm (x q k) (gaussB q k) (q^2) s := by
  have hx := x_ne_zero q hq0 k
  have hnum : -gaussB q k/x q k = -x q k := by
    unfold gaussB
    field_simp [hx] <;> ring
  have hneg := finiteQPoch_add (-q) (q^2) k s
  rw [show (-q)*(q^2)^k = -x q k by unfold x; ring] at hneg
  have hden := finiteQPoch_add (q^4) (q^2) (2*k) s
  rw [← gaussParameter q k] at hden
  unfold kernel weight rowPrefactor Entry_1_3_2.literalTerm
  simp only [poch]
  rw [hneg,hden,rowPower q k s,hnum]
  simp only [div_eq_mul_inv,mul_inv]
  ring

private theorem rowSumEq (q : ℂ) (hq0 : q ≠ 0) (k : ℕ) :
    (∑' s : ℕ, kernel q k s) =
      rowPrefactor q k *
        Entry_1_3_2.series (x q k) (gaussB q k) (q^2) := by
  calc
    _ = ∑' s : ℕ, rowPrefactor q k *
        Entry_1_3_2.literalTerm (x q k) (gaussB q k) (q^2) s :=
      tsum_congr (rowTermEq q hq0 k)
    _ = _ := by
      rw [tsum_mul_left, Entry_1_3_2.tsum_literalTerm_eq_series
        _ _ _ (x_ne_zero q hq0 k)]

private theorem weightedAlphaEq (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) :
    alpha q k * q^((k+1)^2) *
      (poch (-q) (q^2) k/poch (-(q^3)) (q^2) k) =
      (1-q)*lambertTerm q k := by
  have hQ := diskPow q hq 2 (by decide)
  have hx := oneSubNe _ (x_disk q hq k)
  have hxPlus : 1+x q k ≠ 0 := by
    simpa only [sub_neg_eq_add] using
      oneSubNe (-x q k) (by simpa only [norm_neg] using x_disk q hq k)
  have hr : poch (-q) (q^2) k/poch (-(q^3)) (q^2) k =
      (1+q)/(1+x q k) := by
    simpa only [sub_neg_eq_add, x, neg_mul, show q*q^2=q^3 by ring] using
      prefixRatio (-q) (q^2) (by simpa only [norm_neg] using hq) hQ k
  have hp : q^(k^2+k)*q^((k+1)^2) = q^(2*k^2+3*k+1) := by
    rw [← pow_add]
    congr 1 <;> ring
  rw [alpha,hr,lambertTerm,← x_eq_pow q k,← hp]
  field_simp [oneSubNe (q^2) hQ,hx,hxPlus] <;> ring

private theorem rowClosed (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (k : ℕ) :
    (∑' s : ℕ, kernel q k s) =
      (pinf (-(q^3)) (q^2)/pinf (q^4) (q^2)) *
        ((1-q)*lambertTerm q k) := by
  have hQ := diskPow q hq 2 (by decide)
  have h3 := diskPow q hq 3 (by decide)
  have h4 := diskPow q hq 4 (by decide)
  have htailDisk := mulPowDisk (q^4) (q^2) h4 hQ (2*k)
  have hgauss := Entry_1_3_2.crossMultiplied (x q k) (gaussB q k) (q^2)
    hQ (x_ne_zero q hq0 k) (by
      intro s
      rw [gaussParameter]
      exact finiteQPoch_ne_zero_of_norm_lt_one _ _ htailDisk hQ s)
  rw [Entry_1_3_2.crossMultipliedStatement,gaussParameter,
    show -x q k*(q^2) = -(q^3)*(q^2)^k by unfold x; ring] at hgauss
  have hD := finiteQPoch_ne_zero_of_norm_lt_one (q^4) (q^2) h4 hQ (2*k)
  have hN := finiteQPoch_ne_zero_of_norm_lt_one (-(q^3)) (q^2)
    (by simpa only [norm_neg] using h3) hQ k
  have hT := qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ htailDisk hQ
  have hNs := qPochhammerInfinity_eq_finite_mul_shift (-(q^3)) (q^2) hQ k
  have hDs := qPochhammerInfinity_eq_finite_mul_shift (q^4) (q^2) hQ (2*k)
  have hratio :
      poch (-q) (q^2) k/poch (q^4) (q^2) (2*k) *
        Entry_1_3_2.series (x q k) (gaussB q k) (q^2) =
      (pinf (-(q^3)) (q^2)/pinf (q^4) (q^2)) *
        (poch (-q) (q^2) k/poch (-(q^3)) (q^2) k) := by
    simp only [poch,pinf]
    rw [hNs,hDs,hgauss]
    field_simp [hD,hN,hT] <;> ring
  rw [rowSumEq q hq0 k]
  calc
    _ = (alpha q k*q^((k+1)^2)) *
        (poch (-q) (q^2) k/poch (q^4) (q^2) (2*k) *
          Entry_1_3_2.series (x q k) (gaussB q k) (q^2)) := by
      unfold rowPrefactor
      ring
    _ = (pinf (-(q^3)) (q^2)/pinf (q^4) (q^2)) *
          (alpha q k*q^((k+1)^2) *
            (poch (-q) (q^2) k/poch (-(q^3)) (q^2) k)) := by
      rw [hratio]
      ring
    _ = _ := by rw [weightedAlphaEq q hq k]

/-! ## Assemble the two sum orders and the Gauss product -/

private theorem rowScale (q : ℂ) (hq : ‖q‖ < 1) :
    (pinf (-(q^3)) (q^2)/pinf (q^4) (q^2))*(1-q) =
      (1-q)^2*(pinf (-q) (q^2)/pinf (q^2) (q^2)) := by
  have hQ := diskPow q hq 2 (by decide)
  have h4 := diskPow q hq 4 (by decide)
  have hN := qPochhammerInfinity_one_step (-q) (q^2) hQ
  rw [sub_neg_eq_add, show (-q)*(q^2)=-(q^3) by ring] at hN
  have hE := qPochhammerInfinity_one_step (q^2) (q^2) hQ
  rw [show q^2*q^2=q^4 by ring] at hE
  have hD := qPochhammerInfinity_ne_zero_of_norm_lt_one (q^4) (q^2) h4 hQ
  simp only [pinf]
  rw [hN,hE]
  field_simp [oneSubNe (q^2) hQ,hD] <;> ring

private theorem partialFraction (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    (∑' n : ℕ, sourceTerm q n) =
      (pinf (-q) (q^2)/pinf (q^2) (q^2)) * ∑' n : ℕ, lambertTerm q n := by
  have hs := kernelSummable q hq
  apply mul_left_cancel₀ (pow_ne_zero 2 (oneSubNe q hq))
  calc
    (1-q)^2*(∑' n : ℕ, sourceTerm q n) =
        ∑' n : ℕ, (1-q)^2 * sourceTerm q n := by rw [tsum_mul_left]
    _ = ∑' n : ℕ, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, kernel q p.1 p.2 :=
      tsum_congr (fun n => (antidiagonalEq q hq hq0 n).symm)
    _ = ∑' p : ℕ × ℕ, kernel q p.1 p.2 :=
      (Entry_1_7_3.tsum_prod_eq_tsum_antidiagonal _ hs).symm
    _ = ∑' k : ℕ, ∑' s : ℕ, kernel q k s := hs.tsum_prod
    _ = ∑' k : ℕ, (1-q)^2 *
        (pinf (-q) (q^2)/pinf (q^2) (q^2)) * lambertTerm q k := by
      apply tsum_congr
      intro k
      rw [rowClosed q hq hq0 k, ← mul_assoc, rowScale q hq]
    _ = _ := by rw [tsum_mul_left]; ring

private theorem psiReciprocal (q : ℂ) (hq : ‖q‖ < 1) :
    1/ramPsi (-q) = pinf (-q) (q^2)/pinf (q^2) (q^2) := by
  have hn : ‖-q‖ < 1 := by simpa only [norm_neg] using hq
  have hQ := diskPow q hq 2 (by decide)
  have hE := eulerPochhammerInfinity_ne_zero (q^2) hQ
  have hN := qPochhammerInfinity_ne_zero_of_norm_lt_one (-q) (q^2) hn hQ
  have hp : ramPsi (-q) =
      pinf (q^2) (q^2) * pinf q (-q) := by
    change Entry_1_6_6.psi (-q) = _
    rw [Entry_1_6_6.psi_eq_gaussProduct (-q) hn,neg_neg,
      show (-q)^2=q^2 by ring]
  have hr := Entry_1_5_3.reciprocalProduct (-q) hn
  rw [neg_neg, show (-q)^2=q^2 by ring] at hr
  have hprod : ramPsi (-q)*pinf (-q) (q^2) = pinf (q^2) (q^2) := by
    rw [hp,mul_assoc,hr,mul_one]
  have hpsi : ramPsi (-q) ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at hprod
    exact hE hprod.symm
  apply (div_eq_div_iff hpsi hE).2
  simpa only [one_mul,mul_comm] using hprod.symm

/-- Entry 12.3.1, (12.3.1). -/
theorem entry_12_3_1 (q : ℂ) (hq : ‖q‖ < 1) :
    (∑' n : ℕ, poch (-q) (q ^ 2) n * q ^ ((n + 1) ^ 2) /
        poch q (q ^ 2) (n + 1) ^ 2) =
      1 / ramPsi (-q) *
        ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (2 * n ^ 2 + 3 * n + 1) /
          (1 - q ^ (2 * n + 1)) := by
  change (∑' n : ℕ, sourceTerm q n) =
    1/ramPsi (-q) * ∑' n : ℕ, lambertTerm q n
  by_cases hq0 : q = 0
  · subst q
    have hL (n : ℕ) : sourceTerm 0 n = 0 := by
      unfold sourceTerm
      rw [zero_pow (by positivity : (n+1)^2 ≠ 0),mul_zero,zero_div]
    have hR (n : ℕ) : lambertTerm 0 n = 0 := by
      unfold lambertTerm
      rw [zero_pow (by positivity : 2*n^2+3*n+1 ≠ 0),mul_zero,zero_div]
    simp only [hL,hR,tsum_zero,mul_zero]
  · rw [psiReciprocal q hq]
    exact partialFraction q hq hq0

end RNotes.PartI.Chapter12.Entry_12_3_1


