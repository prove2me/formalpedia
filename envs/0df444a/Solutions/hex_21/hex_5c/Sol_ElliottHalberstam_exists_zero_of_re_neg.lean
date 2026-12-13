-- Prove2me | solution 1 for ElliottHalberstam.exists_zero_of_re_neg
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:23:56.826021+00:00
-- url     : https://prove2.me/submissions/cbb7b4d1-675a-418f-afbb-336b3766737e

import Mathlib
import Definitions.hex_2e.hex_2f.Def_EH_SiegelApplication
import Theorems.hex_cc.hex_6e.Thm_ElliottHalberstam_LFunction_ofReal_im
import Theorems.hex_e9.hex_fc.Thm_ElliottHalberstam_LFunction_two_re_pos

open Finset Filter Topology
open ArithmeticFunction hiding log
open scoped ComplexOrder LSeries.notation
open DirichletCharacter
open ElliottHalberstam
variable {q : ℕ} [NeZero q]
theorem solution {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (hχ2 : χ ^ 2 = 1)
    {β : ℝ} (hβ : 0 < β) (hneg : (LFunction χ β).re < 0) :
    ∃ β₁ : ℝ, β < β₁ ∧ β₁ < 1 ∧ LFunction χ β₁ = 0 := by
  set ℓ : ℝ → ℝ := fun σ ↦ (LFunction χ σ).re with hℓ
  have hcont : Continuous ℓ :=
    Complex.continuous_re.comp ((differentiable_LFunction hχ).continuous.comp
      Complex.continuous_ofReal)
  have h2 : 0 < ℓ 2 := by
    have := LFunction_two_re_pos hχ hχ2
    simpa [hℓ] using this
  have hmem : (0 : ℝ) ∈ Set.uIcc (ℓ β) (ℓ 2) := by
    rw [Set.mem_uIcc]; left; exact ⟨hneg.le, h2.le⟩
  obtain ⟨c, hc, hc0⟩ := intermediate_value_uIcc hcont.continuousOn hmem
  rw [Set.mem_uIcc] at hc
  have hcpos : 0 < c := by rcases hc with h | h <;> linarith [h.1]
  have hzero : LFunction χ c = 0 :=
    Complex.ext (by simpa [hℓ] using hc0) (by simpa using LFunction_ofReal_im hχ hχ2 hcpos)
  have hc1 : c < 1 := by
    by_contra h
    rw [not_lt] at h
    exact LFunction_ne_zero_of_one_le_re χ (s := (c : ℂ)) (Or.inl hχ) (by simpa using h) hzero
  have hβc : β ≤ c := by rcases hc with h | h <;> linarith [h.1]
  have hne : β ≠ c := by
    intro h
    rw [← h] at hc0
    exact hneg.ne hc0
  exact ⟨c, lt_of_le_of_ne hβc hne, hc1, hzero⟩
