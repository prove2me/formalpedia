-- Prove2me | solution 1 for LearningBasedRO.Supplement.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:10:23.536893+00:00
-- url     : https://prove2.me/submissions/8d1c8774-ca07-4574-8f40-9dc89875ef79

import Mathlib
import Definitions.hex_84.hex_77.Def_LearningBasedRO_Model
import Definitions.hex_d8.hex_d6.Def_LearningBasedRO_Supplement_Reconstruction

open MeasureTheory

open LearningBasedRO
open LearningBasedRO.Supplement

/-- **Theorem 4 (Monotonic objective improvement).** Under the same assumption as Theorem 3, an
optimal solution `x̂` of the reconstructed robust program (9) is feasible for the chance-constrained
program (8). Moreover, if `x̂₀` is feasible for (8), then `f(x̂) ≤ f(x̂₀)`.
Hong–Huang–Lam, arXiv:1704.04342v2, Theorem 4, p.13.

**Formalization Note** Same encoding as Theorem 3 (`reconQuantile` is the lower
`(1 - ϵ)`-quantile, `kⱼ > 0`, `ξ ↦ gⱼ(x̂₀; ξ)` measurable, `X`, `E` arbitrary, `0 < ϵ < 1`).
`xhat` stands for `x̂`; "an optimal solution of (9)" is the hypothesis `IsReconOptimal`
(feasible for (9) and `f(x̂) ≤ f(x)` for all `x` feasible for (9)); existence is not claimed. -/
theorem solution {X E : Type*} [MeasurableSpace E] (P : Measure E) [IsProbabilityMeasure P]
    (ϵ : ℝ) (hϵ0 : 0 < ϵ) (hϵ1 : ϵ < 1) {l : ℕ} (g : X → E → (Fin l → ℝ)) (b k : Fin l → ℝ)
    (hk : ∀ j, 0 < k j) (x₀ : X) (hg : ∀ j, Measurable fun ξ => g x₀ ξ j) (f : X → ℝ)
    (xhat : X) (hopt : IsReconOptimal P g b k ϵ x₀ f xhat) :
    CCPFeasible P g (Set.Iic b) ϵ xhat ∧
      (CCPFeasible P g (Set.Iic b) ϵ x₀ → f xhat ≤ f x₀) := by
        classical
        set A : ℝ → Set E := fun q => {ξ | ∀ j, (g x₀ ξ j - b j) / k j ≤ q} with hA
        set S : Set ℝ := {q : ℝ | ENNReal.ofReal (1 - ϵ) ≤ P (A q)} with hS
        have hρ : reconQuantile P g b k ϵ x₀ = sInf S := rfl
        set ρ := reconQuantile P g b k ϵ x₀ with hρdef
        have hAmono : Monotone A := by
          intro q q' hqq' ξ hξ j
          exact (hξ j).trans hqq'
        have hAmeas : ∀ q, MeasurableSet (A q) := by
          intro q
          have : A q = ⋂ j, {ξ | (g x₀ ξ j - b j) / k j ≤ q} := by
            ext ξ; simp [hA]
          rw [this]
          exact MeasurableSet.iInter fun j =>
            measurableSet_le (((hg j).sub measurable_const).div_const _) measurable_const
        have hrecon : reconSet P g b k ϵ x₀ = A ρ := by
          ext ξ
          simp only [reconSet, Set.mem_setOf_eq, hA, Pi.le_def, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul]
          refine forall_congr' fun j => ?_
          rw [div_le_iff₀ (hk j)]
          constructor <;> intro h <;> linarith
        have hlt : ENNReal.ofReal (1 - ϵ) < 1 := by
          rw [ENNReal.ofReal_lt_one]; linarith
        -- S nonempty
        have hSne : S.Nonempty := by
          have hU : (⋃ n : ℕ, A n) = Set.univ := by
            ext ξ
            simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
            obtain ⟨n, hn⟩ := exists_nat_ge (∑ j, |(g x₀ ξ j - b j) / k j|)
            refine ⟨n, fun j => ?_⟩
            show (g x₀ ξ j - b j) / k j ≤ (n:ℝ)
            have := Finset.single_le_sum (f := fun j => |(g x₀ ξ j - b j) / k j|)
              (fun j _ => abs_nonneg _) (Finset.mem_univ j)
            exact (le_abs_self _).trans (this.trans hn)
          have ht := tendsto_measure_iUnion_atTop (μ := P) (fun m n hmn => hAmono (Nat.cast_le.mpr hmn))
          rw [hU, measure_univ] at ht
          obtain ⟨n, hn⟩ := (ht.eventually (lt_mem_nhds hlt)).exists
          exact ⟨n, hn.le⟩
        -- all ρ + ε
        have hpos : ∀ ε > 0, ENNReal.ofReal (1 - ϵ) ≤ P (A (ρ + ε)) := by
          intro ε hε
          by_cases hbdd : BddBelow S
          · obtain ⟨q, hqS, hq⟩ := exists_lt_of_csInf_lt hSne (show sInf S < ρ + ε by rw [← hρ]; linarith)
            exact hqS.trans (measure_mono (hAmono hq.le))
          · rw [not_bddBelow_iff] at hbdd
            obtain ⟨q, hqS, hq⟩ := hbdd (ρ + ε)
            exact hqS.trans (measure_mono (hAmono hq.le))
        have hAρ : ENNReal.ofReal (1 - ϵ) ≤ P (A ρ) := by
          have hI : (⋂ n : ℕ, A (ρ + 1 / ((n : ℝ) + 1))) = A ρ := by
            ext ξ
            simp only [Set.mem_iInter, hA, Set.mem_setOf_eq]
            constructor
            · intro h j
              refine le_of_forall_pos_lt_add fun e he => ?_
              obtain ⟨n, hn⟩ := exists_nat_one_div_lt he
              exact lt_of_le_of_lt (h n j) (by linarith)
            · intro h n j
              have : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
              linarith [h j]
          have ht := tendsto_measure_iInter_atTop (μ := P)
            (s := fun n : ℕ => A (ρ + 1 / ((n : ℝ) + 1)))
            (fun n => (hAmeas _).nullMeasurableSet)
            (fun m n hmn => hAmono (by
              have : ((m:ℝ) + 1) ≤ (n:ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
              have := one_div_le_one_div_of_le (by positivity) this
              linarith))
            ⟨0, measure_ne_top _ _⟩
          rw [hI] at ht
          exact ge_of_tendsto ht (Filter.Eventually.of_forall fun n => hpos _ (by positivity))
        refine ⟨?_, ?_⟩
        · unfold CCPFeasible
          refine hAρ.trans (measure_mono ?_)
          rw [← hrecon]
          intro ξ hξ
          exact hopt.1 ξ hξ
        · intro h0
          apply hopt.2
          have h0S : (0:ℝ) ∈ S := by
            show ENNReal.ofReal (1 - ϵ) ≤ P (A 0)
            refine h0.trans (measure_mono ?_)
            intro ξ hξ j
            simp only [Set.mem_setOf_eq, Set.mem_Iic, Pi.le_def] at hξ
            exact div_nonpos_of_nonpos_of_nonneg (by linarith [hξ j]) (hk j).le
          have hρ0 : ρ ≤ 0 := by
            by_cases hbdd : BddBelow S
            · rw [hρ]; exact csInf_le hbdd h0S
            · rw [hρ, Real.sInf_of_not_bddBelow hbdd]
          intro ξ hξ
          simp only [reconSet, Set.mem_setOf_eq, Pi.le_def, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul] at hξ
          simp only [Set.mem_Iic, Pi.le_def]
          intro j
          have := mul_nonpos_of_nonpos_of_nonneg hρ0 (hk j).le
          linarith [hξ j]
