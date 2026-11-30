-- Prove2me | Definitions.hex_69.hex_ed.Def_NRR_EMP_EqualAreaWeightCoercivity
-- name    : NRR_EMP_EqualAreaWeightCoercivity
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T22:48:21.754529+00:00
-- url     : https://prove2.me/theorems/69ed1b3b-ffcd-52bb-8b7c-ce56c6b4fd31
-- title:
--   Equal Area Weight Coercivity
-- statement:
--   Definitions and structural lemmas for Equal Area Weight Coercivity, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/EqualAreaWeightCoercivity.lean

import Mathlib
import Definitions.hex_74.hex_49.Def_NRR_EMP_EqualAreaWeightOutward
import Definitions.hex_65.hex_8a.Def_NRR_EMP_NormalizedAreaDeviation
import Theorems.hex_3f.hex_cc.Thm_NRR_BodySpace_full_body_area
import Theorems.hex_08.hex_d0.Thm_NRR_BodySpace_full_body_carrier
import Theorems.hex_ad.hex_be.Thm_NRR_BodySpace_parentAt_body_area
import Theorems.hex_d9.hex_0a.Thm_NRR_BodySpace_parentAt_body_carrier
import Theorems.hex_7f.hex_15.Thm_NRR_BodySpace_toGeometryConvexBody_area
import Theorems.hex_f3.hex_40.Thm_NRR_BodySpace_toGeometryConvexBody_carrier
import Theorems.hex_2b.hex_ad.Thm_NRR_Config_smul_def
import Theorems.hex_63.hex_47.Thm_NRR_ConvexSubbody_body_carrier
import Theorems.hex_8c.hex_c7.Thm_NRR_ConvexSubbody_coe_to_set
import Theorems.hex_d1.hex_71.Thm_NRR_ConvexSubbody_ext
import Theorems.hex_11.hex_36.Thm_NRR_ConvexSubbody_toNonemptyCompacts_carrier
import Theorems.hex_7c.hex_42.Thm_NRR_ConvexSubbody_widthFunction_def
import Theorems.hex_26.hex_43.Thm_NRR_EMP_NormalizedWeightSpace_coe_zero
import Theorems.hex_ed.hex_36.Thm_NRR_EMP_NormalizedWeightSpace_ext
import Theorems.hex_31.hex_66.Thm_NRR_EMP_WeightNormalized_normalizeWeight
import Theorems.hex_54.hex_c8.Thm_NRR_EMP_areaDeviation_apply
import Theorems.hex_77.hex_1c.Thm_NRR_EMP_areaVec_apply
import Theorems.hex_b2.hex_7c.Thm_NRR_EMP_equalAreaTarget_apply
import Theorems.hex_d7.hex_44.Thm_NRR_EMP_normalizeWeight_apply
import Theorems.hex_6a.hex_ce.Thm_NRR_EMP_normalizedAreaDeviation_coe
import Theorems.hex_fb.hex_4a.Thm_NRR_EMP_weightSum_zero
import Theorems.hex_dc.hex_9b.Thm_NRR_Geometry_ConvexBody_closure_eq
import Theorems.hex_98.hex_db.Thm_NRR_Geometry_ConvexBody_coe_interHalfspace
import Theorems.hex_cd.hex_d2.Thm_NRR_Geometry_ConvexBody_coe_mk
import Theorems.hex_0d.hex_27.Thm_NRR_Geometry_ConvexBody_cutLowerClosed_carrier
import Theorems.hex_04.hex_89.Thm_NRR_Geometry_ConvexBody_cutUpperClosed_carrier
import Theorems.hex_01.hex_70.Thm_NRR_Geometry_ConvexBody_ext
import Theorems.hex_4c.hex_6a.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_carrier
import Theorems.hex_9f.hex_19.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_id
import Theorems.hex_64.hex_64.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_symm
import Theorems.hex_ba.hex_60.Thm_NRR_Geometry_ConvexBody_imageLinearIsometryEquiv_carrier
import Theorems.hex_aa.hex_2e.Thm_NRR_Geometry_ConvexBody_mem_carrier
import Theorems.hex_81.hex_90.Thm_NRR_Geometry_ConvexBody_mem_coe
import Theorems.hex_bb.hex_b1.Thm_NRR_Geometry_ConvexBody_mem_cutLowerClosed
import Theorems.hex_3a.hex_33.Thm_NRR_Geometry_ConvexBody_mem_cutUpperClosed
import Theorems.hex_e9.hex_a3.Thm_NRR_Geometry_ConvexBody_mem_imageLinearEquiv
import Theorems.hex_1e.hex_b5.Thm_NRR_Geometry_ConvexBody_mem_imageLinearIsometryEquiv
import Theorems.hex_3d.hex_04.Thm_NRR_Geometry_ConvexBody_mem_neg
import Theorems.hex_24.hex_54.Thm_NRR_Geometry_ConvexBody_mem_preimageLinearEquiv
import Theorems.hex_7e.hex_74.Thm_NRR_Geometry_ConvexBody_mem_scalePos
import Theorems.hex_20.hex_c2.Thm_NRR_Geometry_ConvexBody_neg_carrier
import Theorems.hex_54.hex_ae.Thm_NRR_Geometry_ConvexBody_preimageLinearEquiv_carrier
import Theorems.hex_d1.hex_97.Thm_NRR_Geometry_ConvexBody_scalePos_carrier
import Theorems.hex_58.hex_c1.Thm_NRR_Geometry_ConvexBody_scalePos_one
import Theorems.hex_3f.hex_99.Thm_NRR_Geometry_ConvexBody_supportFunction_neg_body
import Theorems.hex_c7.hex_0b.Thm_NRR_Geometry_ConvexBody_supportFunction_scalePos
import Theorems.hex_b9.hex_cb.Thm_NRR_Geometry_ConvexBody_supportFunction_smul_direction_of_nonneg
import Theorems.hex_60.hex_88.Thm_NRR_Geometry_ConvexBody_supportFunction_translate
import Theorems.hex_61.hex_b9.Thm_NRR_Geometry_ConvexBody_supportFunction_zero_direction
import Theorems.hex_e9.hex_5c.Thm_NRR_Geometry_ConvexBody_toMathlib_carrier
import Theorems.hex_a3.hex_85.Thm_NRR_Geometry_ConvexBody_widthFunction_def
import Theorems.hex_64.hex_2c.Thm_NRR_Geometry_ConvexBody_widthFunction_neg
import Theorems.hex_cc.hex_35.Thm_NRR_Geometry_ConvexBody_widthFunction_scalePos_body
import Theorems.hex_44.hex_25.Thm_NRR_Geometry_ConvexBody_widthFunction_translate
import Theorems.hex_49.hex_5e.Thm_NRR_Geometry_ConvexBody_widthFunction_zero
import Theorems.hex_95.hex_d4.Thm_NRR_Geometry_circleVec_one_coord
import Theorems.hex_4f.hex_5c.Thm_NRR_Geometry_circleVec_zero_coord
import Theorems.hex_3a.hex_41.Thm_NRR_Geometry_norm_circleVec
import Theorems.hex_e0.hex_0c.Thm_NRR_Geometry_planarPerimeter_neg
import Theorems.hex_06.hex_e3.Thm_NRR_Geometry_planarPerimeter_scalePos
import Theorems.hex_60.hex_60.Thm_NRR_Geometry_planarPerimeter_translate
import Theorems.hex_b2.hex_a7.Thm_NRR_Geometry_widthFunction_neg_body
import Theorems.hex_99.hex_83.Thm_NRR_Halfspace_mem_halfspace
import Theorems.hex_6a.hex_fc.Thm_NRR_Halfspace_of_eq_lowerClosedHalfspace
import Theorems.hex_9a.hex_ba.Thm_NRR_PowerDiagram_areaVec_apply
import Theorems.hex_97.hex_2a.Thm_NRR_PowerDiagram_bodyCellBody_carrier
import Theorems.hex_6e.hex_8b.Thm_NRR_PowerDiagram_bodyCellSet_def
import Theorems.hex_c0.hex_1d.Thm_NRR_PowerDiagram_mem_cell
import Theorems.hex_a8.hex_8f.Thm_NRR_SolidConvexBody_coe_ofConvexBody
attribute [local ext] NRR.ConvexSubbody.ext
attribute [local ext] NRR.EMP.NormalizedWeightSpace.ext
attribute [local ext] NRR.Geometry.ConvexBody.ext
attribute [local simp] NRR.BodySpace.full_body_area
attribute [local simp] NRR.BodySpace.full_body_carrier
attribute [local simp] NRR.BodySpace.parentAt_body_area
attribute [local simp] NRR.BodySpace.parentAt_body_carrier
attribute [local simp] NRR.BodySpace.toGeometryConvexBody_area
attribute [local simp] NRR.BodySpace.toGeometryConvexBody_carrier
attribute [local simp] NRR.Config.smul_def
attribute [local simp] NRR.ConvexSubbody.body_carrier
attribute [local simp] NRR.ConvexSubbody.coe_to_set
attribute [local simp] NRR.ConvexSubbody.toNonemptyCompacts_carrier
attribute [local simp] NRR.ConvexSubbody.widthFunction_def
attribute [local simp] NRR.EMP.NormalizedWeightSpace.coe_zero
attribute [local simp] NRR.EMP.areaDeviation_apply
attribute [local simp] NRR.EMP.areaVec_apply
attribute [local simp] NRR.EMP.equalAreaTarget_apply
attribute [local simp] NRR.EMP.normalizeWeight_apply
attribute [local simp] NRR.EMP.normalizedAreaDeviation_coe
attribute [local simp] NRR.EMP.weightSum_zero
attribute [local simp] NRR.Geometry.ConvexBody.closure_eq
attribute [local simp] NRR.Geometry.ConvexBody.coe_interHalfspace
attribute [local simp] NRR.Geometry.ConvexBody.coe_mk
attribute [local simp] NRR.Geometry.ConvexBody.cutLowerClosed_carrier
attribute [local simp] NRR.Geometry.ConvexBody.cutUpperClosed_carrier
attribute [local simp] NRR.Geometry.ConvexBody.imageLinearEquiv_carrier
attribute [local simp] NRR.Geometry.ConvexBody.imageLinearEquiv_id
attribute [local simp] NRR.Geometry.ConvexBody.imageLinearEquiv_symm
attribute [local simp] NRR.Geometry.ConvexBody.imageLinearIsometryEquiv_carrier
attribute [local simp] NRR.Geometry.ConvexBody.mem_carrier
attribute [local simp] NRR.Geometry.ConvexBody.mem_coe
attribute [local simp] NRR.Geometry.ConvexBody.mem_cutLowerClosed
attribute [local simp] NRR.Geometry.ConvexBody.mem_cutUpperClosed
attribute [local simp] NRR.Geometry.ConvexBody.mem_imageLinearEquiv
attribute [local simp] NRR.Geometry.ConvexBody.mem_imageLinearIsometryEquiv
attribute [local simp] NRR.Geometry.ConvexBody.mem_neg
attribute [local simp] NRR.Geometry.ConvexBody.mem_preimageLinearEquiv
attribute [local simp] NRR.Geometry.ConvexBody.mem_scalePos
attribute [local simp] NRR.Geometry.ConvexBody.neg_carrier
attribute [local simp] NRR.Geometry.ConvexBody.preimageLinearEquiv_carrier
attribute [local simp] NRR.Geometry.ConvexBody.scalePos_carrier
attribute [local simp] NRR.Geometry.ConvexBody.scalePos_one
attribute [local simp] NRR.Geometry.ConvexBody.supportFunction_neg_body
attribute [local simp] NRR.Geometry.ConvexBody.supportFunction_scalePos
attribute [local simp] NRR.Geometry.ConvexBody.supportFunction_smul_direction_of_nonneg
attribute [local simp] NRR.Geometry.ConvexBody.supportFunction_translate
attribute [local simp] NRR.Geometry.ConvexBody.supportFunction_zero_direction
attribute [local simp] NRR.Geometry.ConvexBody.toMathlib_carrier
attribute [local simp] NRR.Geometry.ConvexBody.widthFunction_def
attribute [local simp] NRR.Geometry.ConvexBody.widthFunction_neg
attribute [local simp] NRR.Geometry.ConvexBody.widthFunction_scalePos_body
attribute [local simp] NRR.Geometry.ConvexBody.widthFunction_translate
attribute [local simp] NRR.Geometry.ConvexBody.widthFunction_zero
attribute [local simp] NRR.Geometry.circleVec_one_coord
attribute [local simp] NRR.Geometry.circleVec_zero_coord
attribute [local simp] NRR.Geometry.norm_circleVec
attribute [local simp] NRR.Geometry.planarPerimeter_neg
attribute [local simp] NRR.Geometry.planarPerimeter_scalePos
attribute [local simp] NRR.Geometry.planarPerimeter_translate
attribute [local simp] NRR.Geometry.widthFunction_neg_body
attribute [local simp] NRR.Halfspace.mem_halfspace
attribute [local simp] NRR.Halfspace.of_eq_lowerClosedHalfspace
attribute [local simp] NRR.PowerDiagram.areaVec_apply
attribute [local simp] NRR.PowerDiagram.bodyCellBody_carrier
attribute [local simp] NRR.PowerDiagram.bodyCellSet_def
attribute [local simp] NRR.PowerDiagram.mem_cell
attribute [local simp] NRR.SolidConvexBody.coe_ofConvexBody


set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
noncomputable section
open NRR Geometry RealInnerProductSpace
namespace NRR
namespace EMP
variable {n : Nat}
abbrev WeightE (n : Nat) := EuclideanSpace Real (Fin n)
noncomputable def positiveWeightMass (w : Fin n → Real) : Real :=
  ∑ i, max (w i) 0
lemma positiveWeightMass_nonneg (w : Fin n → Real) :
    0 ≤ positiveWeightMass w := by
  exact Finset.sum_nonneg fun _ _ => le_max_right _ _
noncomputable def weightCoercivityGauge (w : Fin n → Real) : Real :=
  positiveWeightMass (normalizeWeight w) + |weightMean w|
lemma continuous_weightCoercivityGauge :
    Continuous (fun w : WeightE n => weightCoercivityGauge (fun i => w i)) := by
  unfold weightCoercivityGauge positiveWeightMass normalizeWeight weightMean weightSum
  fun_prop
lemma weightCoercivityGauge_nonneg (w : Fin n → Real) :
    0 ≤ weightCoercivityGauge w :=
  add_nonneg (positiveWeightMass_nonneg _) (abs_nonneg _)
lemma normalizeWeight_add_mean (w : Fin n → Real) (i : Fin n) :
    normalizeWeight w i + weightMean w = w i := by
  simp [normalizeWeight_apply]
lemma weightCoercivityGauge_pos_of_ne_zero
    (hn : 0 < n) (w : Fin n → Real) (hw : w ≠ 0) :
    0 < weightCoercivityGauge w := by
  have hnorm : ∑ i, normalizeWeight w i = 0 :=
    WeightNormalized_normalizeWeight w hn
  have hnonneg := weightCoercivityGauge_nonneg w
  refine lt_of_le_of_ne hnonneg ?_
  intro hzero
  have hsum : positiveWeightMass (normalizeWeight w) + |weightMean w| = 0 := by
    simpa [weightCoercivityGauge] using hzero.symm
  have hparts : positiveWeightMass (normalizeWeight w) = 0 ∧ weightMean w = 0 := by
    have hpnonneg := positiveWeightMass_nonneg (normalizeWeight w)
    have habsnonneg := abs_nonneg (weightMean w)
    have hp : positiveWeightMass (normalizeWeight w) = 0 := by linarith
    have habs : |weightMean w| = 0 := by linarith
    exact ⟨hp, abs_eq_zero.mp habs⟩
  have hle : ∀ i, normalizeWeight w i ≤ 0 := by
    intro i
    have hterm_le : max (normalizeWeight w i) 0 ≤
        positiveWeightMass (normalizeWeight w) := by
      unfold positiveWeightMass
      exact Finset.single_le_sum
        (fun j _ => le_max_right (normalizeWeight w j) 0)
        (Finset.mem_univ i)
    have hterm_nonneg : 0 ≤ max (normalizeWeight w i) 0 := le_max_right _ _
    have hterm : max (normalizeWeight w i) 0 = 0 := by linarith [hparts.1]
    exact max_eq_right_iff.mp hterm
  have heq : ∀ i, normalizeWeight w i = 0 := by
    intro i
    have hrest : (∑ j ∈ Finset.univ.erase i, normalizeWeight w j) ≤ 0 := by
      exact Finset.sum_nonpos fun j _ => hle j
    have hsplit :
        (∑ j ∈ Finset.univ.erase i, normalizeWeight w j) +
            normalizeWeight w i = 0 := by
      calc
        (∑ j ∈ Finset.univ.erase i, normalizeWeight w j) +
              normalizeWeight w i = ∑ j, normalizeWeight w j := by
            exact Finset.sum_erase_add Finset.univ (normalizeWeight w) (Finset.mem_univ i)
        _ = 0 := hnorm
    have hge : 0 ≤ normalizeWeight w i := by linarith
    exact le_antisymm (hle i) hge
  apply hw
  funext i
  calc
    w i = normalizeWeight w i + weightMean w :=
      (normalizeWeight_add_mean w i).symm
    _ = 0 := by rw [heq i, hparts.2, add_zero]
theorem exists_positive_gauge_lower_bound_on_sphere
    (hn : 0 < n) :
    ∃ c : Real, 0 < c ∧
      ∀ x : WeightE n, ‖x‖ = 1 →
        c ≤ weightCoercivityGauge (fun i => x i) := by
  have hcont := continuous_weightCoercivityGauge (n := n)
  obtain ⟨x0, hx0⟩ := IsCompact.exists_isMinOn
    (isCompact_sphere (0 : WeightE n) 1)
    (by
      let i0 : Fin n := ⟨0, hn⟩
      refine ⟨EuclideanSpace.single i0 1, ?_⟩
      simp)
    hcont.continuousOn
  refine ⟨weightCoercivityGauge (fun i => x0 i), ?_, ?_⟩
  · apply weightCoercivityGauge_pos_of_ne_zero hn
    intro hzero
    have hxzero : (x0 : WeightE n) = 0 := by
      ext i
      exact congrFun hzero i
    have hxmem := hx0.1
    simp [hxzero] at hxmem
  · intro x hx
    exact hx0.2 (by simpa [Metric.mem_sphere, dist_eq_norm] using hx)
noncomputable def augmentedAreaDeviation
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane)
    (hn : 0 < n) (hs : Function.Injective s)
    (w : WeightE n) : WeightE n :=
  (WithLp.equiv 2 (Fin n → Real)).symm fun i =>
    areaDeviation K s (normalizeWeight fun j => w j) i +
      weightMean (fun j => w j)
end EMP
end NRR
namespace NRR
namespace EMP
open Geometry RealInnerProductSpace
variable {n : Nat}
abbrev WeightE' (n : Nat) := EuclideanSpace Real (Fin n)
noncomputable def equalAreaOutwardRadius
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane)
    (hn : 0 < n) : Real :=
  let c := Classical.choose (exists_positive_gauge_lower_bound_on_sphere hn)
  let T := (n : Real) * (powerGapBound K s + 1) +
    (powerGapBound K s * K.area + 1)
  (T + 1) / c
end EMP
end NRR


