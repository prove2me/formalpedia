-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.measurePreserving_of_distribHaarChar_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:15:54.249183+00:00
-- url     : https://prove2.me/submissions/09cbef2e-3659-4265-a8d7-76e87f0d590c

import Mathlib
import Definitions.hex_46.hex_b0.Def_GroundTheory_AutomorphicForms_GL2_GJFEDefs
import Definitions.hex_7d.hex_11.Def_GroundTheory_AutomorphicForms_MeasuresGL
import Definitions.hex_74.hex_4a.Def_GroundTheory_AutomorphicForms_MeasuresParabolic
import Definitions.hex_4f.hex_68.Def_GroundTheory_AutomorphicForms_GL2_GJLocalFECoeff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic MeasureTheory Measures GJMatrix
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable [MeasurableSpace F] [BorelSpace F]
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution {ι : Type*} [Fintype ι]
    {L : (ι → F) ≃ₗ[F] (ι → F)} (hL : distribHaarChar (ι → F) L = 1)
    (μ₀ : Measure (ι → F)) [μ₀.IsAddHaarMeasure] : MeasurePreserving L μ₀ μ₀ := by
  have hm : Measurable (L : (ι → F) → (ι → F)) := (L.toLinearMap.continuous_on_pi).measurable
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs]
  have h1 : (L : (ι → F) → (ι → F)) ⁻¹' s = L⁻¹ • s := by
    rw [← Set.preimage_smul]
    rfl
  rw [h1, ← distribHaarChar_mul, map_inv, hL, inv_one, ENNReal.coe_one, one_mul]
end GroundTheory.Automorphic.GodementJacquet
