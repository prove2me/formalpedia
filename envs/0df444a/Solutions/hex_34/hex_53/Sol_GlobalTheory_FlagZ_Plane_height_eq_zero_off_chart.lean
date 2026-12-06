-- Prove2me | solution 1 for GlobalTheory.FlagZ.Plane.height_eq_zero_off_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T22:27:28.409206+00:00
-- url     : https://prove2.me/submissions/4c034d0c-7820-4232-bb3d-24c84eb1b539

import Mathlib
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_95.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemSmallSecTrivShift
import Definitions.hex_1d.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ResidueDegreeOfIsClosedImmersion_506cfde0f956a738
import Definitions.hex_30.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsFormOfEqRatioPowMul
import Definitions.hex_34.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedImmersionSurjectiveLine
import Theorems.hex_5f.hex_5d.Thm_GlobalTheory_FlagZ_Plane_mem_range_infty
import Theorems.hex_01.hex_96.Thm_GlobalTheory_FlagZ_Plane_height_infty
import Theorems.hex_16.hex_a5.Thm_GlobalTheory_Adelic_projSys_gen_mem
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
import Theorems.hex_de.hex_69.Thm_ReciprocityTheory_L2DbarEstimates_Y_WeightedAtlas_SmoothFn_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Matrix TopologicalSpace MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.FlagZ GlobalTheory.FlagPoly Formalism.DegreeFormula
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.CechPic GlobalTheory.ArInt
noncomputable section
open GlobalTheory GlobalTheory.FlagZ GlobalTheory.FlagZ.Plane
namespace GlobalTheory.FlagZ.Plane
theorem _root_.solution : ∀ (h : PSpace ℤ 1 → ℝ), (hermitianTwistingSheaf ℤ 1).IsArithHeight h → ∀ z : PSpace ℤ 1, Order.coheight z = 1 → z ∉ chart ℤ 1 0 → h z = 0 := by
  intro h H z hz hn
  have := ProjSpace.isIntegral_of_isDomain ℤ 1
  obtain ⟨w, rfl⟩ := mem_range_infty hn
  have h₁ : infty w ≤ infty (genericPoint _) := (genericPoint_specializes w).map infty.continuous
  have h₂ : infty (genericPoint _) < genericPoint (PSpace ℤ 1) := by
    refine lt_of_le_not_ge (genericPoint_specializes _) fun e => ?_
    have h₃ : genericPoint (PSpace ℤ 1) ∈ chart ℤ 1 0 :=
      Cartier.gen_mem (x := chartι ℤ 1 0 (⊥ : PrimeSpectrum _)) (opensRange_chartι ℤ 1 0 ▸ ⟨_, rfl⟩)
    have h₄ : genericPoint (Sp ℤ) ∈ infty ⁻¹ᵁ chart ℤ 1 0 := by
      have e' : _ = genericPoint (PSpace ℤ 1) := (Specializes.antisymm e (genericPoint_specializes _)).eq
      exact show infty _ ∈ chart ℤ 1 0 from e'.symm ▸ h₃
    rw [infty, pt_preimage_chart] at h₄
    exact h₄ (Ideal.zero_mem _)
  by_cases hne : infty (genericPoint _) = infty w
  · exact hne ▸ height_infty H
  have h₃ := Order.coheight_add_one_le (lt_of_le_not_ge h₁ fun e => hne (Specializes.antisymm h₁ e).eq)
  have h₄ := Order.coheight_add_one_le h₂
  rw [hz] at h₃
  have h₅ : (1 : ℕ∞) + 1 ≤ 1 := (add_le_add_left (le_add_self.trans h₄) 1).trans h₃
  exact absurd h₅ (by decide)
end GlobalTheory.FlagZ.Plane
