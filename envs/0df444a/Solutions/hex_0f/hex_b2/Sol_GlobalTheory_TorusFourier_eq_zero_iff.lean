-- Prove2me | solution 1 for GlobalTheory.TorusFourier.eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:36:51.119303+00:00
-- url     : https://prove2.me/submissions/28d6ed20-a77f-4b91-aabb-a1d9b6c65179

import Mathlib
import Definitions.hex_88.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TofTorMkCIsQuotientMap
import Definitions.hex_8a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CountableOfIsAddFundamentalDomain
import Theorems.hex_33.hex_e4.Thm_GlobalTheory_TorusFourier_integral_span_iff
import Theorems.hex_14.hex_b4.Thm_GlobalTheory_TorusFourier_exists_basis
import Theorems.hex_24.hex_7d.Thm_GlobalTheory_TorusFourier_coeff_eq_cubeCoeff
import Theorems.hex_fd.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_I2_tof_torus_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open MeasureTheory Complex Module
open scoped Pointwise
noncomputable section
open GlobalTheory.TorusFourier
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] {μ : Measure W} [μ.IsAddHaarMeasure]
namespace GlobalTheory.TorusFourier
theorem _root_.solution (L : Submodule ℤ W) [DiscreteTopology L] [IsZLattice ℝ L] {D : Set W}
    (hD : IsAddFundamentalDomain L D μ) {f : W → ℂ} (hc : Continuous f)
    (hf : ∀ l ∈ L, ∀ x, f (x + l) = f x) :
    f = 0 ↔ ∀ χ : W →ₗ[ℝ] ℝ, (∀ l ∈ L, ∃ k : ℤ, χ l = k) → coeff μ D f χ = 0 := by
  refine ⟨fun h χ _ => by simp [h, coeff], fun h => ?_⟩
  obtain ⟨n, ω, rfl⟩ := exists_basis L
  have key := ReciprocityTheory.ChartRestriction.G.I2.tof_torus_unique (fun t : Fin n → ℝ => f (∑ i, t i • ω i))
    (hc.comp (by fun_prop)) (fun x m => by
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      refine hf _ (Submodule.sum_mem _ fun i _ => ?_) _
      rw [Int.cast_smul_eq_zsmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)) (fun m => by
      set χ : W →ₗ[ℝ] ℝ := ∑ i, (m i : ℝ) • ω.coord i with hχd
      have hχω : ∀ i, χ (ω i) = m i := fun i => by
        simp [hχd, Finsupp.single_apply]
      have hχ := (integral_span_iff ω χ).2 fun i => ⟨_, hχω i⟩
      have h1 := h χ hχ
      rw [coeff_eq_cubeCoeff ω hD hf hχ, cubeCoeff] at h1
      rw [← h1]
      have : {x : Fin n → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1} =
          Set.univ.pi fun _ => Set.Ioc 0 1 := by ext; simp
      rw [this]
      refine (setIntegral_congr_set (Measure.pi_Ioc_ae_eq_pi_Icc (μ := fun _ => volume))).trans ?_
      congr 1
      ext t
      rw [mul_comm, eNeg]
      congr 2
      simp only [map_sum, map_smul, hχω, smul_eq_mul]
      push_cast
      simp only [mul_comm (m _ : ℂ), neg_mul])
  ext x
  have := key (ω.repr x)
  simpa using this
end GlobalTheory.TorusFourier
