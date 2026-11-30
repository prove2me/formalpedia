-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_SphereLongitudeCoordinates_cone_volume_3f2e1e19fb18
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T22:19:57.541696+00:00
-- url     : https://prove2.me/submissions/ca686dc2-e131-4b8e-8607-92919a303584

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_aa.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_StatementsSphereLongitude
import Definitions.hex_03.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PSphereLongitudeCoordinates
import Theorems.hex_61.hex_57.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_SphereLongitudeCoordinates_cyl_point_5b82f0aff58b
import Theorems.hex_47.hex_56.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_SphereLongitudeCoordinates_radial_7f636574f698
import Theorems.hex_64.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_SphereLongitudeCoordinates_continuous_spherePoint_a04668be851a
import Theorems.hex_84.hex_cf.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_SphereLongitudeCoordinates_measurePreserving_coords_390d830d4800
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MeasureTheory Set
open scoped ENNReal Pointwise
noncomputable section
namespace GroundTheory.Heights₂.Heights.FlagBundles
namespace SphereLongitudeCoordinates
theorem _root_.solution {s : Set E3} (hs : MeasurableSet s) :
    3 * volume {x : E3 | 0 < ‖x‖ ∧ ‖x‖ < 1 ∧ ‖x‖⁻¹ • x ∈ s} =
      ∫⁻ φ in Ioo (-Real.pi) Real.pi, ∫⁻ c in Ioo (-1 : ℝ) 1,
        s.indicator 1 (spherePoint c φ) := by
  set C := {x : E3 | 0 < ‖x‖ ∧ ‖x‖ < 1 ∧ ‖x‖⁻¹ • x ∈ s} with hCdef
  have hC : MeasurableSet C :=
    (measurableSet_lt measurable_const measurable_norm).inter
      ((measurableSet_lt measurable_norm measurable_const).inter
        ((by fun_prop : Measurable fun x : E3 => ‖x‖⁻¹ • x) hs))
  set G : ℝ × ℝ → ℝ≥0∞ := fun p => s.indicator 1 (spherePoint p.1 p.2) with hGdef
  have hG : Measurable G :=
    (measurable_one.indicator hs).comp SphereLongitudeCoordinates.continuous_spherePoint.measurable
  set H : (ℝ × ℝ) × ℝ → ℝ≥0∞ := fun w => if w.1.1 ^ 2 + w.2 ^ 2 < 1 then
    G (w.2 / Real.sqrt (w.1.1 ^ 2 + w.2 ^ 2), w.1.2) else 0 with hHdef
  have hH : Measurable H :=
    Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) (hG.comp (by fun_prop))
      measurable_const
  have hpt : ∀ p ∈ polarCoord.target, ∀ z : ℝ,
      C.indicator 1 (!₂[p.1 * Real.cos p.2, p.1 * Real.sin p.2, z] : E3) = H (p, z) := by
    intro p hp z
    have hρ : 0 < p.1 := hp.1
    obtain ⟨hn, hd⟩ := SphereLongitudeCoordinates.cyl_point hρ p.2 z
    have hr : 0 < Real.sqrt (p.1 ^ 2 + z ^ 2) := Real.sqrt_pos.2 (by positivity)
    have hlt : Real.sqrt (p.1 ^ 2 + z ^ 2) < 1 ↔ p.1 ^ 2 + z ^ 2 < 1 := by
      rw [Real.sqrt_lt' one_pos, one_pow]
    have hmem : (!₂[p.1 * Real.cos p.2, p.1 * Real.sin p.2, z] : E3) ∈ C ↔
        p.1 ^ 2 + z ^ 2 < 1 ∧ spherePoint (z / Real.sqrt (p.1 ^ 2 + z ^ 2)) p.2 ∈ s := by
      show 0 < ‖_‖ ∧ ‖_‖ < 1 ∧ ‖_‖⁻¹ • _ ∈ s ↔ _
      rw [hn, hd, hlt]
      exact ⟨fun h => h.2, fun h => ⟨hr, h⟩⟩
    change C.indicator 1 _ = if p.1 ^ 2 + z ^ 2 < 1 then
      s.indicator 1 (spherePoint (z / Real.sqrt (p.1 ^ 2 + z ^ 2)) p.2) else 0
    by_cases h1 : p.1 ^ 2 + z ^ 2 < 1 <;>
      by_cases h2 : spherePoint (z / Real.sqrt (p.1 ^ 2 + z ^ 2)) p.2 ∈ s
    · rw [if_pos h1, indicator_of_mem (hmem.2 ⟨h1, h2⟩), indicator_of_mem h2]
      rfl
    · rw [if_pos h1, indicator_of_notMem (fun h => h2 (hmem.1 h).2), indicator_of_notMem h2]
    · rw [if_neg h1, indicator_of_notMem (fun h => h1 (hmem.1 h).1)]
    · rw [if_neg h1, indicator_of_notMem (fun h => h1 (hmem.1 h).1)]
  have hK : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1 * ∫⁻ z, H (p, z) :=
    (by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1).mul hH.lintegral_prod_right'
  have step : volume C =
      ∫⁻ φ in Ioo (-Real.pi) Real.pi, 3⁻¹ * ∫⁻ c in Ioo (-1 : ℝ) 1, G (c, φ) := by
    calc volume C = ∫⁻ x, C.indicator 1 x := (lintegral_indicator_one hC).symm
    _ = ∫⁻ y : ℝ × (ℝ × ℝ), C.indicator 1 (!₂[y.2.1, y.2.2, y.1] : E3) :=
        (SphereLongitudeCoordinates.measurePreserving_coords.lintegral_comp
          (measurable_one.indicator hC)).symm
    _ = ∫⁻ q : ℝ × ℝ, ∫⁻ z, C.indicator 1 (!₂[q.1, q.2, z] : E3) := by
        rw [Measure.volume_eq_prod, lintegral_prod_symm]
        exact ((measurable_one.indicator hC).comp
          SphereLongitudeCoordinates.measurePreserving_coords.measurable).aemeasurable
    _ = ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 * ∫⁻ z, H (p, z) := by
        rw [← lintegral_comp_polarCoord_symm
          (fun q : ℝ × ℝ => ∫⁻ z, C.indicator 1 (!₂[q.1, q.2, z] : E3))]
        refine setLIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp => ?_
        simp only [polarCoord_symm_apply, smul_eq_mul]
        congr 1
        exact lintegral_congr fun z => hpt p hp z
    _ = ∫⁻ ρ in Ioi (0 : ℝ), ∫⁻ φ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal ρ * ∫⁻ z, H ((ρ, φ), z) := by
        rw [polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict,
          lintegral_prod _ hK.aemeasurable]
    _ = ∫⁻ φ in Ioo (-Real.pi) Real.pi, ∫⁻ ρ in Ioi (0 : ℝ),
          ENNReal.ofReal ρ * ∫⁻ z, H ((ρ, φ), z) :=
        lintegral_lintegral_swap hK.aemeasurable
    _ = _ := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun φ _ => ?_
        exact SphereLongitudeCoordinates.radial (fun c => G (c, φ)) (hG.comp (by fun_prop))
  rw [step, lintegral_const_mul' _ _ (by simp), ← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
end SphereLongitudeCoordinates
end GroundTheory.Heights₂.Heights.FlagBundles
