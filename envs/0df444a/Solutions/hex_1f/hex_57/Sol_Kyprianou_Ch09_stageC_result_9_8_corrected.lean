-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_8_corrected
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-02T22:13:20.05661+00:00
-- url     : https://prove2.me/submissions/5532f683-dfa1-489e-a875-b77a7f9e9afd

import Mathlib
import Definitions.hex_29.hex_30.Def_Kyprianou_Ch09_AppellSourceCorrected
import Theorems.hex_a0.hex_30.Thm_Kyprianou_Ch09_stageC_result_9_8_corrected_expansion
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

universe u

theorem solution :
    ∀ {Ω : Type u} [MeasurableSpace Ω]
      (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P],
      Kyprianou.Ch09.C1.lemma98_appellMeanValue_StatementPolynomial P := by
  intro Ω _ P _
  intro Y _hY n _hn _hYnonneg _hYmoment Q hQ x
  obtain ⟨hQ0, hQpoly, hQderiv, hQmom⟩ := hQ
  have hQ' : Kyprianou.Ch09.C1.IsAppellUpToPolynomial P Y n Q :=
    ⟨hQ0, hQpoly, hQderiv, hQmom⟩
  have hexp : ∀ ω, Q n (x + Y ω)
      = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * Q k (Y ω) * x ^ (n - k) :=
    fun ω => Kyprianou.Ch09.stageC_result_9_8_corrected_expansion P Y n Q hQ' x (Y ω)
  have hterm : ∀ k ∈ Finset.range (n + 1),
      Integrable (fun ω => (n.choose k : ℝ) * Q k (Y ω) * x ^ (n - k)) P := by
    intro k hk
    have hk_le : k ≤ n := Nat.lt_succ.mp (Finset.mem_range.mp hk)
    by_cases hk0 : k = 0
    · subst hk0
      have heq : (fun ω => (n.choose 0 : ℝ) * Q 0 (Y ω) * x ^ (n - 0))
          = fun _ => x ^ n := by
        funext ω
        simp [hQ0]
      rw [heq]
      exact integrable_const _
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have hint := (hQmom k hk1 hk_le).1
      have heq : (fun ω => (n.choose k : ℝ) * Q k (Y ω) * x ^ (n - k))
          = fun ω => ((n.choose k : ℝ) * x ^ (n - k)) * Q k (Y ω) := by
        funext ω
        ring
      rw [heq]
      exact hint.const_mul _
  have hfun : (fun ω => Q n (x + Y ω))
      = fun ω => ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * Q k (Y ω) * x ^ (n - k) := funext hexp
  calc (∫ ω, Q n (x + Y ω) ∂P)
      = ∫ ω, ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * Q k (Y ω) * x ^ (n - k) ∂P := by rw [hfun]
    _ = ∑ k ∈ Finset.range (n + 1),
          ∫ ω, (n.choose k : ℝ) * Q k (Y ω) * x ^ (n - k) ∂P :=
        integral_finset_sum _ (fun k hk => hterm k hk)
    _ = ∫ ω, (n.choose 0 : ℝ) * Q 0 (Y ω) * x ^ (n - 0) ∂P := by
        apply Finset.sum_eq_single 0
        · intro k hk hk0
          have hk_le : k ≤ n := Nat.lt_succ.mp (Finset.mem_range.mp hk)
          have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
          have h0 := (hQmom k hk1 hk_le).2
          have heq : (fun ω => (n.choose k : ℝ) * Q k (Y ω) * x ^ (n - k))
              = fun ω => ((n.choose k : ℝ) * x ^ (n - k)) * Q k (Y ω) := by
            funext ω
            ring
          rw [heq, integral_const_mul, h0, mul_zero]
        · intro h
          exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h
    _ = x ^ n := by
        have heq : (fun ω => (n.choose 0 : ℝ) * Q 0 (Y ω) * x ^ (n - 0))
            = fun _ => x ^ n := by
          funext ω
          simp [hQ0]
        rw [heq]
        simp
