-- Prove2me | solution 1 for CarbonPricingTraffic.lemma_4_1_multi_cross_price_symmetry
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:17:01.919748+00:00
-- url     : https://prove2.me/submissions/172cfebe-1a13-4b64-94e6-8244e1dbe7a4

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Theorems.hex_5e.hex_c3.Thm_CarbonPricingTraffic_lemma_4_1_multi_value_function

open Filter Topology in
open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ)
    (g0 : J → N.Path → ℝ) (xf : (J → ℝ) → N.Flow)
    (hxf : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xf l ∈ N.WE τ (Inst.constExt g0) l)
    (l : J → ℝ) (hl : ∀ j, 0 < l j)
    (hv : ∀ᶠ μ in 𝓝 l, DifferentiableAt ℝ (fun μ : J → ℝ =>
      sInf ((fun y => Φ y + ∑ j, μ j * Inst.totalExt (Inst.constExt g0) j y) '' N.feasible)) μ)
    (M : (J → ℝ) →L[ℝ] (J → ℝ))
    (hM : HasFDerivAt (fun μ j => Inst.totalExt (Inst.constExt g0) j (xf μ)) M l) :
    ∀ j k, M (Pi.single k 1) j = M (Pi.single j 1) k := by
  set v : (J → ℝ) → ℝ := fun μ =>
      sInf ((fun y => Φ y + ∑ j, μ j * Inst.totalExt (Inst.constExt g0) j y) '' N.feasible) with hvdef
  set E : (J → ℝ) → J → ℝ := fun μ j => Inst.totalExt (Inst.constExt g0) j (xf μ) with hE
  obtain ⟨-, -, hder⟩ := lemma_4_1_multi_value_function N τ Φ hΦ g0
  -- the linear map `w ↦ (h ↦ ∑ w_j h_j)`
  let Ψ : (J → ℝ) →L[ℝ] ((J → ℝ) →L[ℝ] ℝ) :=
    ∑ j, (ContinuousLinearMap.proj j : (J → ℝ) →L[ℝ] ℝ).smulRight
      (ContinuousLinearMap.proj j : (J → ℝ) →L[ℝ] ℝ)
  have hΨ : ∀ w h : J → ℝ, Ψ w h = ∑ j, w j * h j := by
    intro w h
    simp [Ψ]
  have hpos : ∀ᶠ μ in 𝓝 l, ∀ j, 0 ≤ μ j := by
    rw [Filter.eventually_all]
    intro j
    exact ((continuous_apply j).continuousAt.eventually (lt_mem_nhds (hl j))).mono
      fun μ h => h.le
  have hf : ∀ᶠ μ in 𝓝 l, HasFDerivAt v (Ψ (E μ)) μ := by
    filter_upwards [hv, hpos] with μ hμ hμp
    have hd := hμ.hasFDerivAt
    have heq : fderiv ℝ v μ = Ψ (E μ) := by
      apply ContinuousLinearMap.coe_injective
      apply LinearMap.pi_ext
      intro i a
      have hi := hder μ hμp (fderiv ℝ v μ) hd (xf μ) (hxf μ hμp) i
      have hs : (Pi.single i a : J → ℝ) = a • (Pi.single i 1 : J → ℝ) := by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      simp only [ContinuousLinearMap.coe_coe]
      rw [hs, map_smul, map_smul, ← hi, hΨ]
      simp [Pi.single_apply, E]
    rw [← heq]; exact hd
  have hx : HasFDerivAt (fun μ => Ψ (E μ)) (Ψ.comp M) l := Ψ.hasFDerivAt.comp l hM
  intro j k
  have hsym := second_derivative_symmetric_of_eventually hf hx (Pi.single k 1) (Pi.single j 1)
  simp only [ContinuousLinearMap.comp_apply, hΨ] at hsym
  simpa [Pi.single_apply] using hsym
