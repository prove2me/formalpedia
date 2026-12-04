-- Prove2me | solution 1 for sigmaFiniteOfLevySquareIntegrabilityV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T22:44:32.02846+00:00
-- url     : https://prove2.me/submissions/d6a3cb35-eed6-4079-b594-1be7fd529feb

import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem solution
    (ν : Measure ℝ) (hZero : ν {0} = 0)
    (hInt : (∫⁻ z : ℝ, ENNReal.ofReal (min (1 : ℝ) (z ^ 2)) ∂ν) < ⊤) : SigmaFinite ν := by
  classical
  let E (n : ℕ) := {z : ℝ | 1 / ((n : ℝ) + 1) ≤ z ^ 2}
  let S (n : ℕ) := ({0} : Set ℝ) ∪ E n
  have hE (n : ℕ) : ν (E n) < ⊤ := by
    let c : ℝ := 1 / ((n : ℝ) + 1)
    have hc : 0 < c := by positivity
    have hc1 : c ≤ 1 := by
      dsimp [c]
      rw [div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hm : MeasurableSet (E n) := measurableSet_le measurable_const (continuous_pow 2).measurable
    have hb : ENNReal.ofReal c * ν (E n) ≤
        ∫⁻ z : ℝ, ENNReal.ofReal (min (1 : ℝ) (z ^ 2)) ∂ν := by
      calc
        _ = ∫⁻ z, (E n).indicator (fun _ => ENNReal.ofReal c) z ∂ν := by
          rw [lintegral_indicator hm, lintegral_const, Measure.restrict_apply_univ]
        _ ≤ _ := by
          apply lintegral_mono
          intro z
          by_cases hz : z ∈ E n
          · rw [Set.indicator_of_mem hz]
            exact ENNReal.ofReal_le_ofReal (le_min hc1 hz)
          · simp [Set.indicator_of_notMem hz]
    by_contra! hf
    rw [top_unique hf, ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr hc))] at hb
    exact (not_le_of_gt hInt) hb
  apply Measure.sigmaFinite_of_countable (S := Set.range S) (Set.countable_range S)
  · rintro B ⟨n,rfl⟩
    calc
      ν (S n) ≤ ν {0} + ν (E n) := measure_union_le _ _
      _ < ⊤ := by simpa [hZero] using hE n
  · ext z
    simp only [Set.mem_sUnion, Set.mem_range, Set.mem_univ, iff_true]
    by_cases h : z = 0
    · exact ⟨S 0, ⟨0,rfl⟩, Or.inl (Set.mem_singleton_iff.mpr h)⟩
    · obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sq_pos_of_ne_zero h)
      exact ⟨S n, ⟨n,rfl⟩, Or.inr hn.le⟩
