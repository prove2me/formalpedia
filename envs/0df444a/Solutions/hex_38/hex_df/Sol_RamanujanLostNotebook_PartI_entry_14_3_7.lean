-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_14_3_7
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T07:09:05.023435+00:00
-- url     : https://prove2.me/submissions/7f54254e-8a5a-410d-939c-2e48c941eb15

import Definitions.hex_1e.hex_2a.Def_RamanujanLostNotebook_PartI_ch14_ch14Omega
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_3a.hex_55.Def_RNotes_PartI_Chapter14_Entry_14_3_7
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_14_3_7`

Title: Cubic-root weighted product as an exponential integral.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 14, Entry 14.3.7, p. 322.
Follows from: `RNotes.PartI.Chapter14.Entry_14_3_7.entry_14_3_7 (q : ℝ) : RNotes.PartI.Chapter14.entry_14_3_7 q`, statement def `RNotes.PartI.Chapter14.entry_14_3_7` in `RNotes/PartI/Chapter14/Statements.lean` (hypothesis `0 < q ∧ q < 1`).
Difference: the node adds four conjuncts absent from rnote: the denominators `1 - q ^ (n + 1) * ω ^ 2 ≠ 0`, `Multipliable` of the product, `eulerF t ≠ 0` on `[0, q]`, and `IntervalIntegrable` of the integrand. The rnote proof builds a `HasProd` internally (from the private `log_summable`), which is not exported.
Difference: rnote `fMinus` is `qPochhammerInfinity q q`, platform `eulerF` is `qPochInf q q` (same product); rnote `omega` and platform `ch14Omega` are both `exp (2 π i / 3)` (cast placement of `π` differs).
Difference: rnote writes the integrand as `fMinus (t ^ 3) ^ 9 / fMinus t ^ 3` with real `t` coerced to `ℂ`; the node writes `eulerF ((t : ℂ) ^ 3)`; the cast placement may differ (`push_cast`).
-/
open scoped BigOperators
namespace RamanujanLostNotebook.PartI
/-- Continuity of the Euler product along a continuous map whose values stay
in a fixed closed disk of radius strictly less than one. -/
private theorem entry1437_euler_continuousOn
    (q : ℝ) (h0 : 0 < q) (h1 : q < 1)
    (g : ℝ → ℂ) (hg : ContinuousOn g (Set.Icc 0 q))
    (hbound : ∀ t ∈ Set.Icc 0 q, ‖g t‖ ≤ q) :
    ContinuousOn (fun t : ℝ => eulerF (g t)) (Set.Icc 0 q) := by
  have hs : Summable (fun n : ℕ => q ^ (n + 1)) :=
    (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one h0.le h1)
  have hp : HasProdUniformlyOn
      (fun (n : ℕ) (t : ℝ) => 1 + -(g t * (g t) ^ n))
      (fun t : ℝ => ∏' n : ℕ, (1 + -(g t * (g t) ^ n)))
      (Set.Icc 0 q) := by
    apply Summable.hasProdUniformlyOn_nat_one_add
      (f := fun (n : ℕ) (t : ℝ) => -(g t * (g t) ^ n))
      isCompact_Icc hs
    · refine Filter.Eventually.of_forall ?_
      intro n t ht
      rw [norm_neg, ← pow_succ', norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hbound t ht) _
    · intro n
      exact (hg.mul (hg.pow n)).neg
  have hpartial : ∀ N : ℕ, ContinuousOn
      (fun t : ℝ => ∏ i ∈ Finset.range N, (1 + -(g t * (g t) ^ i)))
      (Set.Icc 0 q) := by
    intro N
    induction N with
    | zero =>
      simpa only [Finset.range_zero, Finset.prod_empty] using
        (continuousOn_const : ContinuousOn (fun _ : ℝ => (1 : ℂ)) (Set.Icc 0 q))
    | succ N ih =>
      simp only [Finset.prod_range_succ]
      exact ih.mul (continuousOn_const.add (hg.mul (hg.pow N)).neg)
  have hc : ContinuousOn
      (fun t : ℝ => ∏' n : ℕ, (1 + -(g t * (g t) ^ n)))
      (Set.Icc 0 q) := by
    apply hp.tendstoUniformlyOn_finsetRange.continuousOn
    exact (Filter.Eventually.of_forall hpartial).frequently
  simpa only [eulerF, qPochInf, sub_eq_add_neg] using hc

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    (∀ n : ℕ, 1 - (q : ℂ) ^ (n + 1) * ch14Omega ^ 2 ≠ 0) ∧
    Multipliable (fun n : ℕ => ((1 - (q : ℂ) ^ (n + 1) * ch14Omega) /
      (1 - (q : ℂ) ^ (n + 1) * ch14Omega ^ 2)) ^ (n + 1)) ∧
    (∀ t : ℝ, t ∈ Set.Icc 0 q → eulerF (t : ℂ) ≠ 0) ∧
    IntervalIntegrable (fun t : ℝ => eulerF ((t : ℂ) ^ 3) ^ 9 / eulerF (t : ℂ) ^ 3) MeasureTheory.volume 0 q ∧
    (∏' n : ℕ, ((1 - (q : ℂ) ^ (n + 1) * ch14Omega) /
      (1 - (q : ℂ) ^ (n + 1) * ch14Omega ^ 2)) ^ (n + 1)) =
      Complex.exp (-(ch14Omega - ch14Omega ^ 2) *
        ∫ t in (0 : ℝ)..q, eulerF ((t : ℂ) ^ 3) ^ 9 / eulerF (t : ℂ) ^ 3) := by
  have hw : ch14Omega = RNotes.PartI.Chapter14.omega := by
    unfold ch14Omega RNotes.PartI.Chapter14.omega
    congr 1 <;> push_cast <;> ring
  have hF (z : ℂ) : eulerF z = RNotes.PartI.Chapter14.fMinus z := rfl
  have hnonzero : ∀ t : ℝ, t ∈ Set.Icc 0 q → eulerF (t : ℂ) ≠ 0 := by
    intro t ht
    rw [hF]
    exact RNotes.eulerPochhammerInfinity_ne_zero (t : ℂ) (by
      simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
        using ht.2.trans_lt h1)
  have hcont₁ : ContinuousOn (fun t : ℝ => eulerF (t : ℂ)) (Set.Icc 0 q) :=
    entry1437_euler_continuousOn q h0 h1 (fun t : ℝ => (t : ℂ))
      (by fun_prop) (by
        intro t ht
        simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1] using ht.2)
  have hcont₃ : ContinuousOn (fun t : ℝ => eulerF ((t : ℂ) ^ 3)) (Set.Icc 0 q) :=
    entry1437_euler_continuousOn q h0 h1 (fun t : ℝ => (t : ℂ) ^ 3)
      (by fun_prop) (by
        intro t ht
        change ‖(t : ℂ) ^ 3‖ ≤ q
        rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
        calc
          t ^ 3 = t * t ^ 2 := by ring
          _ ≤ t * 1 := mul_le_mul_of_nonneg_left
            (pow_le_one₀ ht.1 (ht.2.trans h1.le)) ht.1
          _ = t := mul_one _
          _ ≤ q := ht.2)
  have hc : ContinuousOn
      (fun t : ℝ => eulerF ((t : ℂ) ^ 3) ^ 9 / eulerF (t : ℂ) ^ 3)
      (Set.Icc 0 q) :=
    (hcont₃.pow 9).div (hcont₁.pow 3) (fun t ht => pow_ne_zero 3 (hnonzero t ht))
  have hint : IntervalIntegrable
      (fun t : ℝ => eulerF ((t : ℂ) ^ 3) ^ 9 / eulerF (t : ℂ) ^ 3)
      MeasureTheory.volume 0 q := by
    apply ContinuousOn.intervalIntegrable
    simpa only [Set.uIcc_of_le h0.le] using hc
  have hp := RNotes.PartI.Chapter14.Entry_14_3_7.entry_14_3_7_product_conditions q h0 h1
  refine ⟨?_, ?_, hnonzero, hint, ?_⟩
  · simpa only [hw] using hp.1
  · simpa only [hw] using hp.2
  · have he := RNotes.PartI.Chapter14.Entry_14_3_7.entry_14_3_7 q
    unfold RNotes.PartI.Chapter14.entry_14_3_7 at he
    simpa only [hw, hF, Complex.ofReal_pow] using (he ⟨h0, h1⟩)
