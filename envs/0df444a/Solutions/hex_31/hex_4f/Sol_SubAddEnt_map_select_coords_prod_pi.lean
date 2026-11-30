-- Prove2me | solution 1 for SubAddEnt.map_select_coords_prod_pi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:17:59.233153+00:00
-- url     : https://prove2.me/submissions/1a130a96-c3aa-48a8-910c-95343becd871

import Definitions.hex_11.hex_4c.Def_SLT_GaussianLSI_SubAddEnt_Decomposition
import Definitions.hex_45.hex_51.Def_SLT_GaussianLSI_DualEntApp
import Definitions.hex_39.hex_f3.Def_SLT_GaussianLSI_SubAddEnt_Subadditivity
import Theorems.hex_a7.hex_bd.Thm_LogSobolev_logExtendedReal_zero
attribute [local simp] LogSobolev.logExtendedReal_zero



set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators EReal
noncomputable section
open SubAddEnt
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {μs : Fin n → Measure Ω} [∀ i, IsProbabilityMeasure (μs i)]
local notation "μˢ" => Measure.pi μs
namespace SubAddEnt
theorem _root_.solution (k : Fin (n + 1)) :
    Measure.map (fun p : (Fin n → Ω) × (Fin n → Ω) =>
      fun j : Fin n => if j.val < k.val then p.1 j else p.2 j) (μˢ.prod μˢ) = μˢ := by
  -- Use Measure.pi_eq to prove equality via rectangle sets
  symm
  apply Measure.pi_eq
  intro s hs
  -- Define the selection map
  set φ := fun p : (Fin n → Ω) × (Fin n → Ω) =>
    (fun j : Fin n => if j.val < k.val then p.1 j else p.2 j) with hφ_def
  -- φ is measurable
  have hφ_meas : Measurable φ := by
    apply measurable_pi_lambda
    intro j
    by_cases h : j.val < k.val
    · simp only [hφ_def, if_pos h]; exact measurable_fst.eval
    · simp only [hφ_def, if_neg h]; exact measurable_snd.eval
  rw [Measure.map_apply hφ_meas (MeasurableSet.univ_pi (fun j => hs j))]
  -- Preimage of ∏ⱼ s j under φ
  -- {p : p.1 j ∈ s j for j < k, p.2 j ∈ s j for j ≥ k}
  have preimage_eq : φ ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi (fun j => if j.val < k.val then s j else Set.univ)) ×ˢ
      (Set.univ.pi (fun j => if j.val < k.val then Set.univ else s j)) := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod, hφ_def]
    constructor
    · intro h
      constructor
      · intro j
        by_cases hj : j.val < k.val
        · simp only [if_pos hj]; have := h j; simp only [if_pos hj] at this; exact this
        · simp [hj]
      · intro j
        by_cases hj : j.val < k.val
        · simp [hj]
        · simp only [if_neg hj]; have := h j; simp only [if_neg hj] at this; exact this
    · intro ⟨hx, hy⟩ j
      by_cases hj : j.val < k.val
      · simp only [if_pos hj]; have := hx j; simp only [if_pos hj] at this; exact this
      · simp only [if_neg hj]; have := hy j; simp only [if_neg hj] at this; exact this
  rw [preimage_eq]
  -- Measure of product set: μˢ.prod μˢ (s₁ ×ˢ s₂) = μˢ s₁ * μˢ s₂
  rw [Measure.prod_prod]
  -- First factor: ∏ⱼ (if j < k then μs j (s j) else 1)
  have factor1 : μˢ (Set.univ.pi (fun j => if j.val < k.val then s j else Set.univ)) =
      ∏ j : Fin n, (if j.val < k.val then μs j (s j) else 1) := by
    rw [Measure.pi_pi]
    congr 1 with j
    by_cases hj : j.val < k.val
    · simp [hj]
    · simp only [if_neg hj, measure_univ]
  -- Second factor: ∏ⱼ (if j < k then 1 else μs j (s j))
  have factor2 : μˢ (Set.univ.pi (fun j => if j.val < k.val then Set.univ else s j)) =
      ∏ j : Fin n, (if j.val < k.val then 1 else μs j (s j)) := by
    rw [Measure.pi_pi]
    congr 1 with j
    by_cases hj : j.val < k.val
    · simp only [if_pos hj, measure_univ]
    · simp [hj]
  rw [factor1, factor2]
  -- Product of factors: ∏ⱼ (if j<k then μ else 1) * ∏ⱼ (if j<k then 1 else μ) = ∏ⱼ μ
  rw [← Finset.prod_mul_distrib]
  congr 1 with j
  by_cases hj : j.val < k.val
  · simp [hj]
  · simp [hj]
end SubAddEnt
