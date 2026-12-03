-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.BaseCount.count_of_isEmpty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:27:43.803715+00:00
-- url     : https://prove2.me/submissions/69828f93-a710-434b-92e8-9de774db6aa3

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_15.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsImg
import Definitions.hex_4a.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PtsOverPt
import Definitions.hex_5c.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsMultiHomogProdInt
import Definitions.hex_1c.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ExistsNormalise
import Definitions.hex_21.hex_8f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AevalNeZeroOfNotMem
import Definitions.hex_0b.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_POrbitCompNonvanish
import Definitions.hex_10.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_Imports
import Definitions.hex_8e.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PChartNormPts
import Definitions.hex_01.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PChartSpecCount
import Definitions.hex_a5.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PChartPrimElt
import Definitions.hex_04.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PLocAwaySpec
import Definitions.hex_33.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PChartScalingIndep
import Definitions.hex_f8.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PAdjoinIndepRelfinrank
import Definitions.hex_c9.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PGenFibreChartDeg
import Definitions.hex_55.hex_97.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCoordRatioDeg
import Definitions.hex_09.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ChangeOfModel
import Definitions.hex_40.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PCoordArithOfFnField
import Definitions.hex_3b.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsArithVarOfBlockAlgebraic
import Definitions.hex_e1.hex_28.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MCoordIdealCompLeImageZ
import Definitions.hex_8e.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticFourth
import Theorems.hex_eb.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_PB_BaseCount_count_of_nonempty
import Theorems.hex_1b.hex_15.Thm_GlobalTheory_CompanionTheory_Ar_PB_BaseCount_addOne_inrV
import Theorems.hex_f2.hex_86.Thm_GlobalTheory_CompanionTheory_Ar_PB_BaseCount_blockFnField_addOne
import Theorems.hex_6f.hex_40.Thm_GlobalTheory_CompanionTheory_Ar_PB_BaseCount_blockFnField_one
import Theorems.hex_f4.hex_55.Thm_GlobalTheory_CompanionTheory_Ar_PB_BaseCount_blockFnField_of_isEmpty
import Theorems.hex_0e.hex_7a.Thm_GlobalTheory_CompanionTheory_Ar_PB_BaseCount_ncard_ptsOverPt_addOne
import Theorems.hex_8a.hex_2b.Thm_GlobalTheory_CompanionTheory_Ar_PB_BaseCount_one_mem_mcPts
import Theorems.hex_3d.hex_df.Thm_GlobalTheory_CompanionTheory_Ar_PB_BaseCount_eval_one_ne_zero
import Theorems.hex_f9.hex_c0.Thm_ReciprocityTheory_ChartRestriction_G_AI_I4_isBlockMap_inr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.BaseCount
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {K' : Type} [Fintype K']
  {ι' : K' → Type} [∀ k, Fintype (ι' k)] {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.PB.BaseCount
theorem _root_.solution (hGood : Inter.GenericPointsAvoidBadLocus.Statement) (hChart : Targets.GenFibreChartDeg.Statement)
    [CharZero Ω] [IsEmpty K] {v : (Σ k, ι k) → Σ k, ι' k}
    (y : (Σ k, ι' k) → Ω) (hy : ∀ k, ∃ i, y ⟨k, i⟩ ≠ 0)
    (hpos : 0 < IntermediateField.relfinrank (blockFnField (y ∘ v)) (blockFnField y)) :
    ∃ (D : MRing ι) (a : K → ℕ), IsMultiHomog D a ∧ D ∉ mCoordIdeal (y ∘ v) ∧
      ∀ z ∈ mcPts (mCoordIdeal (y ∘ v)), eval z (map (Int.castRingHom ℂ) D) ≠ 0 →
        (Inter.ptsOverPt (mCoordIdeal y) v z).ncard =
          IntermediateField.relfinrank (blockFnField (y ∘ v)) (blockFnField y) := by
  have e1 : blockFnField (addOne y ∘ inrV (ι := ι') (ι₂ := SingletonBlock)) = blockFnField (y ∘ v) := by
    rw [addOne_inrV, blockFnField_one, blockFnField_of_isEmpty]
  have hy₁ : ∀ k, ∃ i, addOne y ⟨k, i⟩ ≠ 0 := by
    rintro (k | u)
    · exact hy k
    · exact ⟨(), one_ne_zero⟩
  obtain ⟨D, a, hD, hDn, hc⟩ := count_of_nonempty hGood hChart (K := Unit) (ι := SingletonBlock)
    (isBlockMap_inr (ι := ι') (ι₂ := SingletonBlock)) (addOne y) hy₁ (by rwa [e1, blockFnField_addOne])
  have hD0 : D ≠ 0 := fun h => hDn (h ▸ Ideal.zero_mem _)
  have h1 : (fun _ => (1 : ℂ)) ∈ mcPts (mCoordIdeal (addOne y ∘ inrV (ι := ι') (ι₂ := SingletonBlock))) := by
    rw [addOne_inrV]
    exact one_mem_mcPts
  have h2 := hc _ h1 (eval_one_ne_zero hD hD0)
  refine ⟨1, fun _ => 0, fun m _ k => isEmptyElim k, fun h => ?_, fun z _ _ => ?_⟩
  · have h3 : mConeMap (y ∘ v) (1 : MRing ι) = 0 := h
    rw [map_one] at h3
    exact one_ne_zero h3
  · rw [← ncard_ptsOverPt_addOne v y z, h2, e1, blockFnField_addOne]
end GlobalTheory.CompanionTheory.Ar.PB.BaseCount
