-- Prove2me | solution 1 for ReputationExit.lemma_B1_nonnormalized_patient_limit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T02:18:39.604135+00:00
-- url     : https://prove2.me/submissions/ef06b825-1c5d-4251-86cb-bb638bcab07e

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.Tannery

set_option autoImplicit false



namespace ReputationExit.NNPAux

open Filter Topology Set

theorem main (f v : ℕ → ℝ) (hf : ∀ t, f t ∈ Set.Icc (0 : ℝ) 1)
    (hv : ∃ B : ℝ, ∀ t, |v t| ≤ B)
    (hexit : Summable (fun t : ℕ => ∏ s ∈ Finset.range (t + 1), f s)) :
    Summable (fun t : ℕ => v t * ∏ s ∈ Finset.range (t + 1), f s) ∧
    Tendsto (fun δ : ℝ ↦ ∑' t : ℕ, δ ^ t * v t * ∏ s ∈ Finset.range (t + 1), f s)
      (nhdsWithin 1 (Set.Ioo 0 1))
      (nhds (∑' t : ℕ, v t * ∏ s ∈ Finset.range (t + 1), f s)) ∧
    Tendsto (fun δ : ℝ ↦
      (1 - δ) * ∑' t : ℕ, δ ^ t * v t * ∏ s ∈ Finset.range (t + 1), f s)
      (nhdsWithin 1 (Set.Ioo 0 1)) (nhds 0) := by
  obtain ⟨B, hB⟩ := hv
  set g : ℕ → ℝ := fun t => ∏ s ∈ Finset.range (t + 1), f s with hgdef
  have hg0 : ∀ t, 0 ≤ g t := fun t => Finset.prod_nonneg (fun s _ => (hf s).1)
  have hbound : ∀ t, ‖v t * g t‖ ≤ B * g t := by
    intro t
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg0 t)]
    exact mul_le_mul_of_nonneg_right (hB t) (hg0 t)
  have hsumB : Summable (fun t => B * g t) := hexit.mul_left B
  have hsum : Summable (fun t => v t * g t) := Summable.of_norm_bounded hsumB hbound
  have hlim : Tendsto (fun δ : ℝ ↦ ∑' t : ℕ, δ ^ t * v t * g t)
      (nhdsWithin 1 (Set.Ioo 0 1)) (nhds (∑' t : ℕ, v t * g t)) := by
    apply tendsto_tsum_of_dominated_convergence hsumB
    · intro t
      have hc : Continuous (fun δ : ℝ => δ ^ t * v t * g t) := by fun_prop
      have := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Ioo (0 : ℝ) 1))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with δ hδ t
      have h1 : |δ ^ t| ≤ 1 := by
        rw [abs_of_nonneg (pow_nonneg hδ.1.le t)]
        exact pow_le_one₀ hδ.1.le hδ.2.le
      rw [mul_assoc, norm_mul, Real.norm_eq_abs]
      calc |δ ^ t| * ‖v t * g t‖ ≤ 1 * (B * g t) :=
            mul_le_mul h1 (hbound t) (norm_nonneg _) zero_le_one
        _ = B * g t := one_mul _
  refine ⟨hsum, hlim, ?_⟩
  have h1 : Tendsto (fun δ : ℝ => 1 - δ) (nhdsWithin 1 (Set.Ioo 0 1)) (nhds 0) := by
    have hc : Continuous (fun δ : ℝ => 1 - δ) := by fun_prop
    have := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Ioo (0 : ℝ) 1))
    simpa using this
  simpa using h1.mul hlim

end ReputationExit.NNPAux


open Filter Set in
theorem solution (f v : ℕ → ℝ) (hf : ∀ t, f t ∈ Set.Icc (0 : ℝ) 1)
    (hv : ∃ B : ℝ, ∀ t, |v t| ≤ B)
    (hexit : Summable (fun t : ℕ => ∏ s ∈ Finset.range (t + 1), f s)) :
    Summable (fun t : ℕ => v t * ∏ s ∈ Finset.range (t + 1), f s) ∧
    Tendsto (fun δ : ℝ ↦ ∑' t : ℕ, δ ^ t * v t * ∏ s ∈ Finset.range (t + 1), f s)
      (nhdsWithin 1 (Set.Ioo 0 1))
      (nhds (∑' t : ℕ, v t * ∏ s ∈ Finset.range (t + 1), f s)) ∧
    Tendsto (fun δ : ℝ ↦
      (1 - δ) * ∑' t : ℕ, δ ^ t * v t * ∏ s ∈ Finset.range (t + 1), f s)
      (nhdsWithin 1 (Set.Ioo 0 1)) (nhds 0) :=
  ReputationExit.NNPAux.main f v hf hv hexit
