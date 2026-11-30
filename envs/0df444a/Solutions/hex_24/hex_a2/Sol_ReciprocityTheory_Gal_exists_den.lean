-- Prove2me | solution 1 for ReciprocityTheory.Gal.exists_den
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-22T20:29:35.961768+00:00
-- url     : https://prove2.me/submissions/eb3d9271-4c37-4a26-a45d-e187a45bd055

import Definitions.hex_ab.hex_2d.Def_ReciprocityTheory_GaloisValuations_GlobalA
import Definitions.hex_c1.hex_b2.Def_ReciprocityTheory_GaloisValuations_GlobalB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
open NumberField IsDedekindDomain Pointwise
open scoped nonZeroDivisors
open ReciprocityTheory ReciprocityTheory.Gal
variable {Ω : Type*} [Field Ω]
namespace ReciprocityTheory.Gal
theorem _root_.solution (F : Type*) [Field F] [NumberField F] [Algebra F Ω] [IsAlgClosure F Ω]
    (A : ValuationSubring Ω) {x : Ω} (hx : A.valuation x ≤ 1) :
    ∃ s t : Ω, IsIntegral ℤ s ∧ IsIntegral ℤ t ∧ A.valuation s = 1 ∧ s * x = t := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap F Ω).injective
  have hxF : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  have hxQ : IsIntegral ℚ x := isIntegral_trans x hxF
  let E := IntermediateField.adjoin ℚ ({x} : Set Ω)
  have : FiniteDimensional ℚ E := IntermediateField.adjoin.finiteDimensional hxQ
  have : NumberField E := ⟨⟩
  let x' : E := ⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩
  let M : FractionalIdeal (𝓞 E)⁰ E := 1 + FractionalIdeal.spanSingleton _ x'
  have h1M : (1 : E) ∈ M := by
    have hle1 : (1 : FractionalIdeal (𝓞 E)⁰ E) ≤ M := by
      simp only [M, ← FractionalIdeal.sup_eq_add]; exact le_sup_left
    exact hle1 (FractionalIdeal.one_mem_one _)
  have hxM : x' ∈ M := by
    have hle1 : FractionalIdeal.spanSingleton (𝓞 E)⁰ x' ≤ M := by
      simp only [M, ← FractionalIdeal.sup_eq_add]; exact le_sup_right
    exact hle1 (FractionalIdeal.mem_spanSingleton_self _ _)
  have hM : M ≠ 0 := by
    intro h
    rw [h] at h1M
    exact one_ne_zero ((FractionalIdeal.mem_zero_iff _).mp h1M)
  have hMM : M * M⁻¹ = 1 := mul_inv_cancel₀ hM
  obtain ⟨α, hα, β, hβ, e⟩ : ∃ α ∈ M⁻¹, ∃ β ∈ M⁻¹, α + x' * β = 1 := by
    have h1 : (1 : E) ∈ M * M⁻¹ := by rw [hMM]; exact FractionalIdeal.one_mem_one _
    have e2 : M * M⁻¹ = M⁻¹ ⊔ FractionalIdeal.spanSingleton _ x' * M⁻¹ := by
      simp only [M, add_mul, one_mul, FractionalIdeal.sup_eq_add]
    rw [e2, ← FractionalIdeal.mem_coe, FractionalIdeal.coe_sup, Submodule.mem_sup] at h1
    obtain ⟨α, hα, z, hz, e⟩ := h1
    obtain ⟨β, hβ, rfl⟩ := FractionalIdeal.mem_singleton_mul.mp hz
    exact ⟨α, hα, β, hβ, e⟩
  have hint : ∀ γ ∈ M⁻¹, IsIntegral ℤ (γ : Ω) ∧ IsIntegral ℤ ((γ * x' : E) : Ω) := by
    intro γ hγ
    rw [FractionalIdeal.mem_inv_iff hM] at hγ
    have key : ∀ z : E, z ∈ (1 : FractionalIdeal (𝓞 E)⁰ E) → IsIntegral ℤ (z : Ω) := by
      intro z hz
      obtain ⟨z', rfl⟩ := (FractionalIdeal.mem_one_iff _).mp hz
      have : IsIntegral ℤ (algebraMap (𝓞 E) E z') := z'.2
      exact this.map (IsScalarTower.toAlgHom ℤ E Ω)
    exact ⟨by simpa using key _ (hγ 1 h1M), key _ (hγ x' hxM)⟩
  have hle : ∀ γ ∈ M⁻¹, A.valuation (γ : Ω) ≤ 1 := fun γ hγ =>
    (A.valuation_le_one_iff _).mpr (mem_of_isIntegral_int A (hint γ hγ).1)
  by_cases ha : A.valuation (α : Ω) = 1
  · exact ⟨α, _, (hint α hα).1, (hint α hα).2, ha, by simp [x']⟩
  by_cases hb : A.valuation (β : Ω) = 1
  · exact ⟨β, _, (hint β hβ).1, (hint β hβ).2, hb, by simp [x', mul_comm]⟩
  exfalso
  have ha' : A.valuation (α : Ω) < 1 := lt_of_le_of_ne (hle α hα) ha
  have hb' : A.valuation (β : Ω) < 1 := lt_of_le_of_ne (hle β hβ) hb
  have e' : (α : Ω) + x * (β : Ω) = 1 := by
    have := congrArg (fun z : E => (z : Ω)) e
    simpa [x'] using this
  have : A.valuation ((α : Ω) + x * (β : Ω)) < 1 := by
    refine Valuation.map_add_lt _ ha' ?_
    rw [Valuation.map_mul]
    calc A.valuation x * A.valuation (β : Ω) ≤ 1 * A.valuation (β : Ω) := mul_le_mul_left hx _
      _ < 1 := by rw [one_mul]; exact hb'
  rw [e', Valuation.map_one] at this
  exact lt_irrefl _ this
end ReciprocityTheory.Gal
