-- Prove2me | solution 1 for GroundTheory.Automorphic.Reduction.isHaarMeasure_map_expDiag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:47:24.315131+00:00
-- url     : https://prove2.me/submissions/e686433a-9b02-406f-8a95-c48ffce99597

import Mathlib
import Definitions.hex_cf.hex_07.Def_GroundTheory_AutomorphicForms_ReductionLocalVolumeTorus
import Definitions.hex_31.hex_24.Def_GroundTheory_AutomorphicForms_RealIwasawaIntegration
import Definitions.hex_4e.hex_f2.Def_GroundTheory_AutomorphicForms_ReductionLocalVolumeGL
import Theorems.hex_02.hex_81.Thm_GroundTheory_Automorphic_Reduction_expDiag_add
import Theorems.hex_3c.hex_59.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_castSucc
import Theorems.hex_04.hex_0b.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_last
import Theorems.hex_ad.hex_41.Thm_GroundTheory_Automorphic_coe_diagConj
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_e5.hex_41.Thm_GroundTheory_Automorphic_diagUnipotentHomeomorph_apply
import Theorems.hex_a4.hex_54.Thm_GroundTheory_Automorphic_iwasawaDelta_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Reduction.chamberCoords_castSucc
attribute [local simp] GroundTheory.Automorphic.Reduction.chamberCoords_last
attribute [local simp] GroundTheory.Automorphic.coe_diagConj
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.diagUnipotentHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.iwasawaDelta_one



set_option autoImplicit false
open MeasureTheory Measure Set Matrix
open scoped NNReal ENNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Reduction
variable {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
variable [MeasurableSpace (GL (Fin (m + 1)) 𝕜)] [BorelSpace (GL (Fin (m + 1)) 𝕜)]
namespace GroundTheory.Automorphic.Reduction
theorem _root_.solution :
    (Measure.map (expDiag 𝕜 m) (volume : Measure (Fin (m + 1) → ℝ))).IsHaarMeasure := by
  have hmeas : Measurable (expDiag 𝕜 m) := (expDiag 𝕜 m).continuous.measurable
  have h1 : IsFiniteMeasureOnCompacts (Measure.map (expDiag 𝕜 m) (volume : Measure (Fin (m + 1) → ℝ))) := by
    refine ⟨fun C hC => ?_⟩
    rw [Measure.map_apply hmeas hC.isClosed.measurableSet]
    rw [← (expDiag 𝕜 m).image_symm]
    exact (hC.image (expDiag 𝕜 m).symm.continuous).measure_lt_top
  have h2 : (Measure.map (expDiag 𝕜 m) (volume : Measure (Fin (m + 1) → ℝ))).IsMulLeftInvariant := by
    refine ⟨fun a => ?_⟩
    obtain ⟨z, rfl⟩ := (expDiag 𝕜 m).surjective a
    rw [Measure.map_map (measurable_const_mul _) hmeas]
    have : (fun x => expDiag 𝕜 m z * x) ∘ expDiag 𝕜 m = expDiag 𝕜 m ∘ (fun x => z + x) := by
      funext x; simp [expDiag_add]
    rw [this, ← Measure.map_map hmeas (measurable_const_add z), map_add_left_eq_self]
  have h3 : (Measure.map (expDiag 𝕜 m) (volume : Measure (Fin (m + 1) → ℝ))).IsOpenPosMeasure := by
    refine ⟨fun U hU hne => ?_⟩
    rw [Measure.map_apply hmeas hU.measurableSet]
    exact (hU.preimage (expDiag 𝕜 m).continuous).measure_ne_zero volume
      (hne.preimage (expDiag 𝕜 m).surjective)
  exact {}
end GroundTheory.Automorphic.Reduction
