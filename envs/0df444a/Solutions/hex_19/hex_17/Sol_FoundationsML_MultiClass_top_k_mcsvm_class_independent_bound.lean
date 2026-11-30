-- Prove2me | solution 1 for FoundationsML.MultiClass.top_k_mcsvm_class_independent_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:07:18.203708+00:00
-- url     : https://prove2.me/submissions/3147f8a7-1156-47be-a9b6-fb217c4330f1

import Mathlib
import Theorems.hex_a7.hex_9d.Thm_FoundationsML_MultiClass_top_k_mcsvm_gaussian_data_dependent_bound_measurable

open MeasureTheory ProbabilityTheory Finset

theorem solution {n c d : ℕ} (hn : 1 ≤ n) (hc : 1 ≤ c)
    (D : Measure (EuclideanSpace ℝ (Fin d) × Fin c)) [IsProbabilityMeasure D]
    (Λ : ℝ) (hΛ : 0 ≤ Λ) (k : ℕ) (hk : 1 ≤ k) (hkc : k ≤ c)
    (C : ℝ) (hC : 0 < C) (hkC : C * c ≤ k)
    (BΨ : ℝ) (hBΨ : 0 < BΨ) :
    let hS : (univ.powersetCard k : Finset (Finset (Fin c))).Nonempty :=
      powersetCard_nonempty.2 (by simpa using hkc)
    let Ψ : Fin c → (Fin c → ℝ) → ℝ := fun y t => max 0 ((1 / (k : ℝ)) *
      (univ.powersetCard k).sup' hS (fun A => ∑ j ∈ A, ((if y = j then 0 else 1) + t j - t y)))
    let H : Set (EuclideanSpace ℝ (Fin d) → Fin c → ℝ) :=
      {h | ∃ w : Fin c → EuclideanSpace ℝ (Fin d), (∑ j, ‖w j‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤ Λ ∧
        h = fun x j => inner ℝ (w j) x}
    (∀ h ∈ H, ∀ x y, Ψ y (h x) ∈ Set.Icc 0 BΨ) →
    (∀ h ∈ H, Measurable (fun z : EuclideanSpace ℝ (Fin d) × Fin c => Ψ z.2 (h z.1))) →
    Measurable (fun S : Fin n → EuclideanSpace ℝ (Fin d) × Fin c =>
      sSup ((fun h : EuclideanSpace ℝ (Fin d) → Fin c → ℝ => (∫ z, Ψ z.2 (h z.1) ∂D) -
        (1 / (n : ℝ)) * ∑ i, Ψ (S i).2 (h (S i).1)) '' H)) →
    Measurable (fun W : (Fin n → EuclideanSpace ℝ (Fin d) × Fin c) ×
        (Fin n → EuclideanSpace ℝ (Fin d) × Fin c) =>
      sSup ((fun h : EuclideanSpace ℝ (Fin d) → Fin c → ℝ => (1 / (n : ℝ)) *
        ∑ i, (Ψ (W.2 i).2 (h (W.2 i).1) - Ψ (W.1 i).2 (h (W.1 i).1))) '' H)) →
    (∀ σ : Fin n → Bool, Measurable (fun S : Fin n → EuclideanSpace ℝ (Fin d) × Fin c =>
      sSup ((fun h : EuclideanSpace ℝ (Fin d) → Fin c → ℝ => (1 / (n : ℝ)) *
        ∑ i, (if σ i then (1 : ℝ) else -1) * Ψ (S i).2 (h (S i).1)) '' H))) →
    ∀ δ : ℝ, 0 < δ → δ < 1 →
    1 - δ ≤ (Measure.pi (fun _ : Fin n => D)
      {S : Fin n → EuclideanSpace ℝ (Fin d) × Fin c | ∀ h ∈ H, (∫ z, Ψ z.2 (h z.1) ∂D) -
        (1 / (n : ℝ)) * ∑ i, Ψ (S i).2 (h (S i).1) -
        3 * BΨ * Real.sqrt (Real.log (2 / δ) / (2 * n)) ≤
        2 * Λ * Real.sqrt Real.pi / n * Real.sqrt (∑ i, ‖(S i).1‖ ^ 2) *
          (1 / Real.sqrt C + 1)}).toReal := by
  intro hS Ψ H hb hm hΦ hghost hrad δ hδ hδ1
  have h16 := FoundationsML.MultiClass.top_k_mcsvm_gaussian_data_dependent_bound_measurable
    hn hc D Λ hΛ k hk hkc BΨ hBΨ hb hm hΦ hghost hrad δ hδ hδ1
  refine h16.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_))
  intro S hS h hh
  refine (hS h hh).trans ?_
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hratio : Real.sqrt c / Real.sqrt k ≤ 1 / Real.sqrt C := by
    rw [div_le_div_iff₀ (Real.sqrt_pos.2 hk0) (Real.sqrt_pos.2 hC), one_mul, ← Real.sqrt_mul (Nat.cast_nonneg c)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hK : 0 ≤ 2 * Λ * Real.sqrt Real.pi / n * Real.sqrt (∑ i, ‖(S i).1‖ ^ 2) := by positivity
  exact mul_le_mul_of_nonneg_left (by linarith) hK
