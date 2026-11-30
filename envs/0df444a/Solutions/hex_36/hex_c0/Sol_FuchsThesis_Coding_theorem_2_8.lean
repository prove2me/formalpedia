-- Prove2me | solution 1 for FuchsThesis.Coding.theorem_2_8
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T21:59:12.510008+00:00
-- url     : https://prove2.me/submissions/9732ed83-2918-4e10-96cb-22887110f302

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Push
import Definitions.hex_6e.hex_ae.Def_FuchsThesis_Coding_minLength
import Definitions.hex_13.hex_10.Def_BBPSSW_Distill_shannonBits
import Theorems.hex_63.hex_50.Thm_FuchsThesis_Coding_lemma_2_3_existence
import Theorems.hex_28.hex_26.Thm_FuchsThesis_Coding_eq_2_140

namespace FuchsThesis.Coding
open scoped BigOperators
private theorem p2m_shannon_cost {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hp1 : ∑ i, p i = 1) :
    (∑ i, p i * (-Real.logb 2 (p i) + 1)) = BBPSSW.Distill.shannonBits p + 1 := by
  simp only [mul_add, mul_neg, mul_one, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    BBPSSW.Distill.shannonBits, hp1]

private theorem p2m_shannon_min_le {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (c : ι → List Bool) (hc : IsInstantaneous c) :
    minLength p ≤ expLength p c := by
  unfold minLength
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨d, _, rfl⟩
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hp0 i) (by positivity))
  · exact ⟨c, hc, rfl⟩

private theorem p2m_shannon_kraft {x : ℝ} (hx : 0 < x) (k : ℤ)
    (hk : -Real.logb 2 x ≤ (k : ℝ)) : (2 : ℝ) ^ (-k) ≤ x := by
  rw [← Real.rpow_intCast, Int.cast_neg, ← Real.rpow_logb (by norm_num : (0:ℝ) < 2)
    (by norm_num : (2:ℝ) ≠ 1) hx]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
end FuchsThesis.Coding
open scoped BigOperators
namespace FuchsThesis.Coding

/-- Fuchs, *Distinguishability and Accessible Information in Quantum Theory*,
arXiv:quant-ph/9601020v1, Theorem 2.8 (Shannon), eq. (2.137), p.39 (PDF p.48): "Suppose messages
`x₁, …, xₙ` occur with probabilities `p(x₁), …, p(xₙ)`. Then the minimal average codeword length
`l̄_min` for a binary instantaneous coding of these messages satisfies
`H(p) ≤ l̄_min ≤ H(p) + 1`, where `H(p)` is the Shannon information of the distribution `p(xᵢ)`
measured in bits."

**Formalization Note.** Messages form an arbitrary finite type `ι` (nonempty, since the
probabilities sum to one); `p` is any probability distribution, zero probabilities included.
`l̄_min` is `minLength p`, the infimum of `∑ᵢ p(xᵢ) l(xᵢ)` over all binary instantaneous
(prefix-free) codes; `H(p)` is the published `BBPSSW.Distill.shannonBits p = −∑ᵢ pᵢ log₂ pᵢ`
(eq. (2.113) with `C = 1`, p.32; `Real.logb 2 0 = 0` gives `0 log 0 = 0`). The upper bound is the source's non-strict one: with zero probabilities it can be attained (e.g. `p = (1, 0)`, where
`H(p) = 0` and every instantaneous code gives the first message a nonempty codeword). -/
theorem _root_.solution {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    BBPSSW.Distill.shannonBits p ≤ minLength p ∧ minLength p ≤ BBPSSW.Distill.shannonBits p + 1 := by
  classical
  let k₀ (i : ι) : ℤ := ⌊-Real.logb 2 (p i)⌋ + 1
  let a (i : ι) : ℝ := if 0 < p i then (2 : ℝ) ^ (-(k₀ i)) else 0
  have hpos : ∃ i, 0 < p i := by
    by_contra! h
    have hz : ∑ i, p i = 0 := Finset.sum_eq_zero (fun i _ => le_antisymm (h i) (hp0 i))
    linarith
  have ha (i : ι) (hi : 0 < p i) : a i < p i := by
    unfold a
    rw [if_pos hi, ← Real.rpow_intCast, Int.cast_neg,
      ← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hi]
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    have hk : -Real.logb 2 (p i) < (k₀ i : ℝ) := by
      simpa [k₀] using Int.lt_floor_add_one (-Real.logb 2 (p i))
    linarith
  have hslack : (∑ i, a i) < 1 := by
    rw [← hp1]
    refine Finset.sum_lt_sum (fun i _ => ?_) ?_
    · by_cases hi : 0 < p i
      · exact (ha i hi).le
      · simpa [a, hi] using hp0 i
    · obtain ⟨i, hi⟩ := hpos
      exact ⟨i, Finset.mem_univ i, ha i hi⟩
  let N : ℝ := Fintype.card ι
  have hN : 0 ≤ N := by positivity
  let ε := (1 - ∑ i, a i) / (N + 1)
  have hε : 0 < ε := div_pos (sub_pos.mpr hslack) (by linarith)
  have hlimit : (∑ i, a i) + N * ε ≤ 1 := by
    have he : ε * (N + 1) = 1 - ∑ i, a i := div_mul_cancel₀ _ (by linarith)
    nlinarith
  let kZ : ℤ := ⌈-Real.logb 2 ε⌉
  let k (i : ι) : ℤ := if 0 < p i then k₀ i else kZ
  have hK : ∑ i, (2 : ℝ) ^ (-(k i)) ≤ 1 := by
    calc
      _ ≤ ∑ i, (a i + ε) := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : 0 < p i
        · simpa [a, k, hi] using hε.le
        · simp only [a, k, if_neg hi, zero_add]
          exact p2m_shannon_kraft hε kZ (Int.le_ceil _)
      _ = (∑ i, a i) + N * ε := by simp [N, Finset.sum_add_distrib]
      _ ≤ 1 := hlimit
  obtain ⟨c, hc, hlen⟩ := lemma_2_3_existence k hK
  refine ⟨?_, (p2m_shannon_min_le p hp0 c hc).trans ?_⟩
  · unfold minLength
    refine le_csInf ⟨expLength p c, c, hc, rfl⟩ ?_
    rintro l ⟨d, hd, rfl⟩
    exact sub_nonneg.mp (eq_2_140 p hp0 hp1 d hd)
  · rw [← p2m_shannon_cost p hp1]
    unfold expLength
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : 0 < p i
    · apply mul_le_mul_of_nonneg_left _ (hp0 i)
      have he : ((c i).length : ℝ) = (k i : ℝ) := by exact_mod_cast hlen i
      rw [he]
      simp only [k, if_pos hi, k₀, Int.cast_add, Int.cast_one]
      linarith [Int.floor_le (-Real.logb 2 (p i))]
    · simp [le_antisymm (le_of_not_gt hi) (hp0 i)]


end FuchsThesis.Coding

