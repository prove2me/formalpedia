-- Prove2me | solution 1 for AuctionsExperiments.lemma_B_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:02:51.782003+00:00
-- url     : https://prove2.me/submissions/95a96fba-156a-47ca-9b5e-e5ad8c0e5c29

import Mathlib
import Definitions.hex_69.hex_dc.Def_AuctionsExperiments_Lehmann

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
open AuctionsExperiments

theorem solution {X₁ X₂ : Type*} [Lattice X₁] [Lattice X₂] [MeasurableSpace X₁]
    [MeasurableSpace X₂] (Θ : Set ℝ) (H₁ : ℝ → Measure X₁) (H₂ : ℝ → Measure X₂)
    (hprob₂ : ∀ θ ∈ Θ, IsProbabilityMeasure (H₂ θ)) (φ : ℝ → X₂ → X₁)
    (hφ : IsMonotoneFamily Θ H₂ φ)
    (hrel : ∀ θ ∈ Θ, ∀ E : Set X₁, MeasurableSet E → H₁ θ E = H₂ θ (φ θ ⁻¹' E))
    (E : Set X₂) (hE : IsUpperSet E) (hEm : MeasurableSet E) (θs : ℝ) (hθs : θs ∈ Θ) :
    (∀ θ ∈ Θ, 0 ≤ ((H₁ θ (upperClosure (φ θs '' E) : Set X₁)).toReal - (H₂ θ E).toReal) *
      (θ - θs)) ∧
    H₁ θs (upperClosure (φ θs '' E) : Set X₁) = H₂ θs E := by
  set Es : Set X₁ := (upperClosure (φ θs '' E) : Set X₁) with hEs
  have hEsm : MeasurableSet Es := hφ.2.2.2 θs hθs E hEm
  -- upper direction
  have hup : ∀ θ ∈ Θ, θs ≤ θ → H₂ θ E ≤ H₁ θ Es := by
    intro θ hθ hle
    rw [hrel θ hθ Es hEsm]
    apply measure_mono
    intro x hx
    show φ θ x ∈ Es
    rw [hEs, SetLike.mem_coe, mem_upperClosure]
    exact ⟨φ θs x, ⟨x, hx, rfl⟩, hφ.2.2.1 θ hθ θs hθs hle x⟩
  -- lower direction
  have hdown : ∀ θ ∈ Θ, θ ≤ θs → H₁ θ Es ≤ H₂ θ E := by
    intro θ hθ hle
    rw [hrel θ hθ Es hEsm]
    obtain ⟨S, hSm, hS0, hSemb⟩ := hφ.2.1 θ hθ
    calc H₂ θ (φ θ ⁻¹' Es) ≤ H₂ θ (E ∪ Sᶜ) := by
          apply measure_mono
          intro x hx
          by_cases hxS : x ∈ S
          · left
            have hx' : φ θ x ∈ Es := hx
            rw [hEs, SetLike.mem_coe, mem_upperClosure] at hx'
            obtain ⟨_, ⟨z, hz, rfl⟩, hzx⟩ := hx'
            have h1 : φ θ z ≤ φ θ x := le_trans (hφ.2.2.1 θs hθs θ hθ hle z) hzx
            exact hE (hSemb z x hxS h1) hz
          · right; exact hxS
      _ ≤ H₂ θ E + H₂ θ Sᶜ := measure_union_le _ _
      _ = H₂ θ E := by rw [hS0, add_zero]
  have hfin : ∀ θ ∈ Θ, H₁ θ Es ≠ ∞ := by
    intro θ hθ
    haveI := hprob₂ θ hθ
    rw [hrel θ hθ Es hEsm]; exact measure_ne_top _ _
  refine ⟨fun θ hθ => ?_, le_antisymm (hdown θs hθs le_rfl) (hup θs hθs le_rfl)⟩
  haveI := hprob₂ θ hθ
  rcases le_total θs θ with hle | hle
  · apply mul_nonneg
    · rw [sub_nonneg]
      exact ENNReal.toReal_mono (hfin θ hθ) (hup θ hθ hle)
    · linarith
  · apply mul_nonneg_of_nonpos_of_nonpos
    · rw [sub_nonpos]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (hdown θ hθ hle)
    · linarith
