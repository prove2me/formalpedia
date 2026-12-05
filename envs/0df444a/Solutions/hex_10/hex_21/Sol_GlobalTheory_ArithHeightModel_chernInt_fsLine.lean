-- Prove2me | solution 1 for GlobalTheory.ArithHeightModel.chernInt_fsLine
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:11:35.582718+00:00
-- url     : https://prove2.me/submissions/db3485c1-6ae1-4ad6-8d9a-b8e70a967932

import Mathlib
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Definitions.hex_aa.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VolumeBallOne
import Definitions.hex_95.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemSmallSecTrivShift
import Theorems.hex_18.hex_68.Thm_GlobalTheory_ArithHeightModel_chernDens_fsLine
import Theorems.hex_8f.hex_b6.Thm_GlobalTheory_ArithHeightModel_integral_dens
import Theorems.hex_d7.hex_11.Thm_GlobalTheory_ArithHeightModel_isCInf_fsLine
import Theorems.hex_d7.hex_d5.Thm_GlobalTheory_Weight_chernPart_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open ReciprocityTheory.L2DbarEstimates (V cHess leviV wd wdb bas)
open GlobalTheory.Points GlobalTheory.ChartGlue GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier
open scoped ContDiff ENNReal
open GlobalTheory GlobalTheory.ArithHeightModel
variable {k : Type} [CommRing k] {σ : k →+* ℂ} {D : ℕ}
theorem solution : (fsLine σ).ChernIntegrableOn 1 univ (fun _ => 1) ∧
    (fsLine σ).chernInt 1 univ (fun _ => 1) = 1 := by
  have : Smooth (CanonLB.affStr k 1) := SmoothOfRelativeDimension.smooth 1 _
  have : QuasiCompact (CanonLB.affStr k 1) := inferInstance
  have him : (std σ 1).e '' univ = univ := (std σ 1).e.image_source_eq_target
  have hn (v : V 1) : 0 ≤ 1 / Real.pi * (u v ^ 2)⁻¹ := by have := Real.pi_pos; positivity
  have h₁ : (fsLine σ).chernPart 1 1 univ = 1 := by
    rw [Weight.chernPart_apply isCInf_fsLine 1 (std σ 1) .univ fun _ _ => trivial, him]
    simp only [chernDens_fsLine, Units.val_one, Int.cast_one, one_mul, Measure.restrict_univ]
    rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.of_integral_ne_zero
      (integral_dens.trans_ne one_ne_zero)) (.of_forall hn), integral_dens, ENNReal.ofReal_one]
  have h₂ : (fsLine σ).chernPart 1 (-1) = 0 := by
    rw [← Measure.measure_univ_eq_zero,
      Weight.chernPart_apply isCInf_fsLine (-1) (std σ 1) .univ fun _ _ => trivial, him]
    refine setLIntegral_eq_zero .univ fun v _ => ENNReal.ofReal_eq_zero.2 ?_
    rw [chernDens_fsLine]
    simpa using hn v
  have : IsProbabilityMeasure ((fsLine σ).chernPart 1 1) := ⟨h₁⟩
  refine ⟨⟨integrableOn_univ.2 (integrable_const _), h₂ ▸ integrableOn_univ.2 (integrable_const _)⟩, ?_⟩
  simp [Weight.chernInt, h₂]
