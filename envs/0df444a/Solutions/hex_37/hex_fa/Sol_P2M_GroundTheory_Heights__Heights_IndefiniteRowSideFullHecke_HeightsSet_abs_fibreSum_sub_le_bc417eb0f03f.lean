-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_abs_fibreSum_sub_le_bc417eb0f03f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:06:52.409987+00:00
-- url     : https://prove2.me/submissions/2958dc63-7811-4ca8-bf7e-f3a4dbc65825

import Mathlib
import Definitions.hex_f3.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_FiniteSupportHeight
import Definitions.hex_d2.hex_12.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_IsSaturatedFirstCoordinateLine
import Definitions.hex_4b.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_CurveComplexPoint
import Definitions.hex_53.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedA
import Definitions.hex_57.hex_f6.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_SegreEqSmulOfEqvGen
import Theorems.hex_27.hex_44.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_fibre_finite_card_457c96a91af3
import Theorems.hex_01.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_maDensity_zero_266106b74133

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo MeasureTheory
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)]
variable {e : ℕ}
omit [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet
theorem _root_.solution (P : Ideal (MRing ι))
    (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (0 + 1) → ℂ)) (φ : Fin 0 → ((Σ k, ι k) → ℂ) → ℝ)
    (g g' : ((Σ k, ι k) → ℂ) → ℝ) {c : ℝ} (hc0 : 0 ≤ c) (hP : 0 < degC P)
    (hg : ∀ z ∈ mcPts P, |g z - g' z| ≤ c) (y : Fin 0 → ℂ) :
    |(∑ᶠ w ∈ fibre P Ψ y, sheetDensity P Ψ φ g y w) - ∑ᶠ w ∈ fibre P Ψ y, sheetDensity P Ψ φ g' y w|
      ≤ c * degC P := by
  classical
  obtain ⟨hfin, hcard⟩ := fibre_finite_card P Ψ y hP
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_mem_eq_finite_toFinset_sum _ hfin,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ w ∈ hfin.toFinset, |sheetDensity P Ψ φ g y w - sheetDensity P Ψ φ g' y w| ≤ c := by
    intro w _
    unfold sheetDensity
    split_ifs with hγ
    · rw [maDensity_zero, mul_one, mul_one]
      exact hg _ (hγ.choose_spec.2.self_of_nhds).2.1
    · simpa using hc0
  refine (Finset.sum_le_card_nsmul _ _ c hterm).trans ?_
  rw [nsmul_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ hc0
  have : hfin.toFinset.card = Nat.card (fibre P Ψ y) := by
    rw [← Set.ncard_eq_toFinset_card _ hfin, Nat.card_coe_set_eq]
  rw [this]
  exact_mod_cast hcard
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet
