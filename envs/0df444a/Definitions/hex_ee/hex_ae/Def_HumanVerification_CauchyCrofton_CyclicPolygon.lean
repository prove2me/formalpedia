-- Prove2me | Definitions.hex_ee.hex_ae.Def_HumanVerification_CauchyCrofton_CyclicPolygon
-- name    : HumanVerification_CauchyCrofton_CyclicPolygon
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T16:16:28.635128+00:00
-- url     : https://prove2.me/theorems/eeaec0b7-c0af-56e2-818b-8aada222e843
-- title:
--   Cyclic Polygon
-- statement:
--   Definitions and structural lemmas for Cyclic Polygon, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/CyclicPolygon.lean

import Definitions.hex_6a.hex_e5.Def_HumanVerification_CauchyCrofton_Radial
import Theorems.hex_f0.hex_a5.Thm_HumanVerification_CauchyCrofton_circleVec_cone_identity
import Theorems.hex_05.hex_ed.Thm_HumanVerification_CauchyCrofton_cross_circleVec
import Theorems.hex_e5.hex_6c.Thm_HumanVerification_CauchyCrofton_cross_self
import Theorems.hex_a1.hex_2a.Thm_HumanVerification_CauchyCrofton_cross_smul_left
import Theorems.hex_32.hex_fa.Thm_HumanVerification_CauchyCrofton_cross_smul_right
import Theorems.hex_6a.hex_77.Thm_HumanVerification_CauchyCrofton_exists_angle
import Theorems.hex_f7.hex_25.Thm_HumanVerification_CauchyCrofton_inner_rot
import Theorems.hex_fa.hex_80.Thm_HumanVerification_CauchyCrofton_radPt_eq
import Theorems.hex_1a.hex_ac.Thm_HumanVerification_CauchyCrofton_radPt_periodic
import Theorems.hex_28.hex_e9.Thm_HumanVerification_CauchyCrofton_rad_pos
import Theorems.hex_52.hex_af.Thm_HumanVerification_CauchyCrofton_rot_ne_zero
import Theorems.hex_dc.hex_9b.Thm_NRR_Geometry_ConvexBody_closure_eq
import Theorems.hex_cd.hex_d2.Thm_NRR_Geometry_ConvexBody_coe_mk
import Theorems.hex_4c.hex_6a.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_carrier
import Theorems.hex_9f.hex_19.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_id
import Theorems.hex_64.hex_64.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_symm
import Theorems.hex_ba.hex_60.Thm_NRR_Geometry_ConvexBody_imageLinearIsometryEquiv_carrier
import Theorems.hex_aa.hex_2e.Thm_NRR_Geometry_ConvexBody_mem_carrier
import Theorems.hex_81.hex_90.Thm_NRR_Geometry_ConvexBody_mem_coe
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
import Theorems.hex_dd.hex_09.Thm_NRR_HumanExport_ConvexFigureModel_carrier_ofBody_apply
import Theorems.hex_28.hex_61.Thm_NRR_HumanExport_ConvexFigureModel_toBody_carrier
import Theorems.hex_a8.hex_8f.Thm_NRR_SolidConvexBody_coe_ofConvexBody
import Theorems.hex_03.hex_01.Thm_NRR_ZeroSum_smul_def
attribute [local simp] HumanVerification.CauchyCrofton.inner_rot
attribute [local simp] NRR.Geometry.ConvexBody.closure_eq
attribute [local simp] NRR.Geometry.ConvexBody.coe_mk
attribute [local simp] NRR.Geometry.ConvexBody.imageLinearEquiv_carrier
attribute [local simp] NRR.Geometry.ConvexBody.imageLinearEquiv_id
attribute [local simp] NRR.Geometry.ConvexBody.imageLinearEquiv_symm
attribute [local simp] NRR.Geometry.ConvexBody.imageLinearIsometryEquiv_carrier
attribute [local simp] NRR.Geometry.ConvexBody.mem_carrier
attribute [local simp] NRR.Geometry.ConvexBody.mem_coe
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
attribute [local simp] NRR.HumanExport.ConvexFigureModel.carrier_ofBody_apply
attribute [local simp] NRR.HumanExport.ConvexFigureModel.toBody_carrier
attribute [local simp] NRR.SolidConvexBody.coe_ofConvexBody
attribute [local simp] NRR.ZeroSum.smul_def


set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
namespace HumanVerification.CauchyCrofton
structure AngleSystem where
  /-- Number of sample directions. -/
  m : ℕ
  /-- The angles, indexed by `ℤ` and increasing by `2π` after `m` steps. -/
  θ : ℤ → ℝ
  strictMono : StrictMono θ
  period : ∀ j : ℤ, θ (j + m) = θ j + 2 * Real.pi
  gap_lt : ∀ j : ℤ, θ (j + 1) - θ j < Real.pi / 2
namespace AngleSystem
variable (A : AngleSystem)
theorem gap_pos (j : ℤ) : 0 < A.θ (j + 1) - A.θ j :=
  sub_pos.2 (A.strictMono (by omega))
theorem m_pos : 0 < A.m := by
  rcases Nat.eq_zero_or_pos A.m with h | h
  · exfalso
    have := A.period 0
    rw [h] at this
    simp at this
  · exact h
theorem period_zsmul (j : ℤ) (k : ℤ) :
    A.θ (j + k * A.m) = A.θ j + k * (2 * Real.pi) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
      have : j + ((n : ℤ) + 1) * A.m = (j + (n : ℤ) * A.m) + A.m := by ring
      rw [this, A.period, ih]
      push_cast
      ring
  | pred n ih =>
      have h1 : j + (-(n : ℤ) - 1) * A.m + A.m = j + (-(n : ℤ)) * A.m := by ring
      have h2 := A.period (j + (-(n : ℤ) - 1) * A.m)
      rw [h1, ih] at h2
      push_cast at h2 ⊢
      linarith
theorem exists_lt_angle (t : ℝ) : ∃ j : ℤ, t < A.θ j := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((t - A.θ 0) / (2 * Real.pi))
  refine ⟨0 + (n : ℤ) * A.m, ?_⟩
  rw [A.period_zsmul 0 (n : ℤ)]
  rw [div_lt_iff₀ Real.two_pi_pos] at hn
  push_cast
  linarith
theorem exists_angle_le (t : ℝ) : ∃ j : ℤ, A.θ j ≤ t := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((A.θ 0 - t) / (2 * Real.pi))
  refine ⟨0 + (-(n : ℤ)) * A.m, ?_⟩
  rw [A.period_zsmul 0 (-(n : ℤ))]
  rw [div_lt_iff₀ Real.two_pi_pos] at hn
  push_cast
  linarith
theorem exists_index (t : ℝ) : ∃ j : ℤ, A.θ j ≤ t ∧ t < A.θ (j + 1) := by
  obtain ⟨j0, hj0⟩ := A.exists_angle_le t
  obtain ⟨j1, hj1⟩ := A.exists_lt_angle t
  have hbdd : ∀ z ∈ {z : ℤ | A.θ z ≤ t}, z ≤ j1 := by
    intro z hz
    by_contra hcon
    push Not at hcon
    exact absurd (le_trans (le_of_lt (A.strictMono hcon)) hz) (not_le.2 hj1)
  obtain ⟨j, hj, hjmax⟩ := Int.exists_greatest_of_bdd ⟨j1, hbdd⟩ ⟨j0, hj0⟩
  refine ⟨j, hj, ?_⟩
  by_contra hcon
  push Not at hcon
  exact absurd (hjmax (j + 1) hcon) (by omega)
theorem exists_index_mem_range (t : ℝ) (ht : t ∈ Set.Ico (A.θ 0) (A.θ 0 + 2 * Real.pi)) :
    ∃ j : ℤ, 0 ≤ j ∧ j < A.m ∧ A.θ j ≤ t ∧ t < A.θ (j + 1) := by
  obtain ⟨j, hj1, hj2⟩ := A.exists_index t
  refine ⟨j, ?_, ?_, hj1, hj2⟩
  · by_contra hcon
    push Not at hcon
    have : j + 1 ≤ 0 := by omega
    have hle : A.θ (j + 1) ≤ A.θ 0 := A.strictMono.monotone this
    have := ht.1
    linarith
  · by_contra hcon
    push Not at hcon
    have hle : A.θ (A.m : ℤ) ≤ A.θ j := A.strictMono.monotone hcon
    have hper : A.θ ((A.m : ℤ)) = A.θ 0 + 2 * Real.pi := by
      have := A.period 0
      simpa using this
    have := ht.2
    linarith
end AngleSystem
variable (K : Body) (A : AngleSystem)
def vtx (j : ℤ) : Point2 := radPt K (A.θ j)
def polyVerts : Set Point2 := insert 0 (Set.range fun j : Fin A.m => vtx K A (j : ℤ))
def polySet : Set Point2 := convexHull ℝ (polyVerts K A)
def edge (j : ℤ) : Set Point2 := segment ℝ (vtx K A j) (vtx K A (j + 1))
def nrm (j : ℤ) : Point2 := rot (vtx K A j - vtx K A (j + 1))
def dd (j : ℤ) : ℝ := cross (vtx K A j) (vtx K A (j + 1))
variable {K A}
theorem vtx_periodic_zsmul (j k : ℤ) : vtx K A (j + k * A.m) = vtx K A j := by
  rw [vtx, vtx, A.period_zsmul j k]
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
      have : A.θ j + ((n : ℤ) + 1 : ℤ) * (2 * Real.pi)
          = (A.θ j + (n : ℤ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
      rw [this, radPt_periodic, ih]
  | pred n ih =>
      have h1 : A.θ j + (-(n : ℤ) : ℤ) * (2 * Real.pi)
          = (A.θ j + (-(n : ℤ) - 1 : ℤ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
      rw [← ih, h1, radPt_periodic]
theorem vtx_mem_polyVerts (j : ℤ) : vtx K A j ∈ polyVerts K A := by
  have hm : 0 < (A.m : ℤ) := by exact_mod_cast A.m_pos
  have hmod : 0 ≤ j % A.m ∧ j % A.m < A.m := ⟨Int.emod_nonneg j (by omega), Int.emod_lt_of_pos j hm⟩
  have hsplit : j = j % A.m + (j / A.m) * A.m := by
    rw [Int.emod_add_ediv_mul j (A.m : ℤ)]
  have heq : vtx K A j = vtx K A (j % A.m) := by
    conv_lhs => rw [hsplit]
    exact vtx_periodic_zsmul _ _
  rw [heq]
  have hlt : (j % A.m).toNat < A.m := by omega
  refine Set.mem_insert_iff.2 (Or.inr ⟨⟨(j % A.m).toNat, hlt⟩, ?_⟩)
  show vtx K A (((⟨(j % A.m).toNat, hlt⟩ : Fin A.m) : ℤ)) = vtx K A (j % A.m)
  congr 1
  simp [Int.toNat_of_nonneg hmod.1]
theorem finite_polyVerts : (polyVerts K A).Finite :=
  (Set.finite_range _).insert _
theorem isCompact_polySet : IsCompact (polySet K A) :=
  (finite_polyVerts (K := K) (A := A)).isCompact_convexHull (𝕜 := ℝ)
theorem convex_polySet : Convex ℝ (polySet K A) := convex_convexHull _ _
theorem zero_mem_polySet : (0 : Point2) ∈ polySet K A :=
  subset_convexHull _ _ (Set.mem_insert _ _)
theorem vtx_mem_polySet (j : ℤ) : vtx K A j ∈ polySet K A :=
  subset_convexHull _ _ (vtx_mem_polyVerts j)
theorem edge_subset_polySet (j : ℤ) : edge K A j ⊆ polySet K A :=
  (convex_polySet).segment_subset (vtx_mem_polySet j) (vtx_mem_polySet (j + 1))
theorem inner_vtx_nrm_left (j : ℤ) :
    (inner ℝ (vtx K A j) (nrm K A j) : ℝ) = dd K A j := by
  simp only [nrm, dd, inner_rot, cross]
  simp [PiLp.sub_apply]
  ring
theorem inner_vtx_nrm_right (j : ℤ) :
    (inner ℝ (vtx K A (j + 1)) (nrm K A j) : ℝ) = dd K A j := by
  simp only [nrm, dd, inner_rot, cross]
  simp [PiLp.sub_apply]
  ring
theorem dd_pos (h0 : (0 : Point2) ∈ interior (K : Set Point2)) (j : ℤ) : 0 < dd K A j := by
  have hgap := A.gap_pos j
  have hgap2 := A.gap_lt j
  have hsin : 0 < Real.sin (A.θ (j + 1) - A.θ j) :=
    Real.sin_pos_of_pos_of_lt_pi hgap (by linarith [Real.pi_pos])
  have h1 : 0 < rad K (A.θ j) := rad_pos h0 _
  have h2 : 0 < rad K (A.θ (j + 1)) := rad_pos h0 _
  rw [dd, vtx, vtx, radPt_eq, radPt_eq, cross_smul_left, cross_smul_right, cross_circleVec]
  positivity
theorem nrm_ne_zero (h0 : (0 : Point2) ∈ interior (K : Set Point2)) (j : ℤ) :
    nrm K A j ≠ 0 := by
  apply rot_ne_zero
  intro hzero
  have hv : vtx K A j = vtx K A (j + 1) := by
    have := sub_eq_zero.mp hzero
    exact this
  have := dd_pos h0 (K := K) (A := A) j
  rw [dd, hv, cross_self] at this
  exact lt_irrefl 0 this
theorem inner_circleVec_nrm_left (h0 : (0 : Point2) ∈ interior (K : Set Point2)) (j : ℤ) :
    (inner ℝ (circleVec (A.θ j)) (nrm K A j) : ℝ) = dd K A j / rad K (A.θ j) := by
  have hr : 0 < rad K (A.θ j) := rad_pos h0 _
  have := inner_vtx_nrm_left (K := K) (A := A) j
  rw [vtx, radPt_eq, real_inner_smul_left] at this
  field_simp [hr.ne'] at this ⊢
  linarith
theorem inner_circleVec_nrm_right (h0 : (0 : Point2) ∈ interior (K : Set Point2)) (j : ℤ) :
    (inner ℝ (circleVec (A.θ (j + 1))) (nrm K A j) : ℝ) = dd K A j / rad K (A.θ (j + 1)) := by
  have hr : 0 < rad K (A.θ (j + 1)) := rad_pos h0 _
  have := inner_vtx_nrm_right (K := K) (A := A) j
  rw [vtx, radPt_eq, real_inner_smul_left] at this
  field_simp [hr.ne'] at this ⊢
  linarith
theorem circleVec_cone_sector (j : ℤ) (t : ℝ) :
    Real.sin (A.θ (j + 1) - t) • circleVec (A.θ j)
        + Real.sin (t - A.θ j) • circleVec (A.θ (j + 1))
      = Real.sin (A.θ (j + 1) - A.θ j) • circleVec t :=
  circleVec_cone_identity _ _ _
theorem inner_circleVec_nrm_pos (h0 : (0 : Point2) ∈ interior (K : Set Point2))
    {j : ℤ} {t : ℝ} (h1 : A.θ j ≤ t) (h2 : t ≤ A.θ (j + 1)) :
    0 < (inner ℝ (circleVec t) (nrm K A j) : ℝ) := by
  have hgap := A.gap_pos j
  have hgap2 := A.gap_lt j
  have hpi := Real.pi_pos
  have hsgap : 0 < Real.sin (A.θ (j + 1) - A.θ j) :=
    Real.sin_pos_of_pos_of_lt_pi hgap (by linarith)
  have hcone := congrArg (fun z : Point2 => (inner ℝ z (nrm K A j) : ℝ))
    (circleVec_cone_sector (A := A) j t)
  simp only [inner_add_left, real_inner_smul_left] at hcone
  rw [inner_circleVec_nrm_left h0, inner_circleVec_nrm_right h0] at hcone
  have hd := dd_pos h0 (K := K) (A := A) j
  have hr1 : 0 < rad K (A.θ j) := rad_pos h0 _
  have hr2 : 0 < rad K (A.θ (j + 1)) := rad_pos h0 _
  have hs1 : 0 ≤ Real.sin (A.θ (j + 1) - t) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hs2 : 0 ≤ Real.sin (t - A.θ j) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  rcases eq_or_lt_of_le h2 with rfl | hlt
  · simp only [sub_self, Real.sin_zero, zero_mul, zero_add] at hcone
    nlinarith [div_pos hd hr2]
  · have hpos : 0 < Real.sin (A.θ (j + 1) - t) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    nlinarith [div_pos hd hr1, div_pos hd hr2]
def rayPt (K : Body) (A : AngleSystem) (j : ℤ) (t : ℝ) : Point2 :=
  (dd K A j / (inner ℝ (circleVec t) (nrm K A j) : ℝ)) • circleVec t
theorem rayPt_mem_edge (h0 : (0 : Point2) ∈ interior (K : Set Point2))
    {j : ℤ} {t : ℝ} (h1 : A.θ j ≤ t) (h2 : t ≤ A.θ (j + 1)) :
    rayPt K A j t ∈ edge K A j := by
  have hgap := A.gap_pos j
  have hgap2 := A.gap_lt j
  have hpi := Real.pi_pos
  have hsgap : 0 < Real.sin (A.θ (j + 1) - A.θ j) :=
    Real.sin_pos_of_pos_of_lt_pi hgap (by linarith)
  have hc := inner_circleVec_nrm_pos h0 h1 h2
  have hd := dd_pos h0 (K := K) (A := A) j
  have hr1 : 0 < rad K (A.θ j) := rad_pos h0 _
  have hr2 : 0 < rad K (A.θ (j + 1)) := rad_pos h0 _
  have hs1 : 0 ≤ Real.sin (A.θ (j + 1) - t) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hs2 : 0 ≤ Real.sin (t - A.θ j) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  set c : ℝ := (inner ℝ (circleVec t) (nrm K A j) : ℝ) with hcdef
  set a : ℝ := (dd K A j / c) *
    (Real.sin (A.θ (j + 1) - t) / (Real.sin (A.θ (j + 1) - A.θ j) * rad K (A.θ j))) with hadef
  set b : ℝ := (dd K A j / c) *
    (Real.sin (t - A.θ j) / (Real.sin (A.θ (j + 1) - A.θ j) * rad K (A.θ (j + 1)))) with hbdef
  have ha : 0 ≤ a := by
    rw [hadef]; positivity
  have hb : 0 ≤ b := by
    rw [hbdef]; positivity
  have hcomb : a • vtx K A j + b • vtx K A (j + 1) = rayPt K A j t := by
    rw [vtx, vtx, radPt_eq, radPt_eq, smul_smul, smul_smul, rayPt]
    have e1 : a * rad K (A.θ j)
        = (dd K A j / (c * Real.sin (A.θ (j + 1) - A.θ j))) * Real.sin (A.θ (j + 1) - t) := by
      rw [hadef]; field_simp
    have e2 : b * rad K (A.θ (j + 1))
        = (dd K A j / (c * Real.sin (A.θ (j + 1) - A.θ j))) * Real.sin (t - A.θ j) := by
      rw [hbdef]; field_simp
    rw [e1, e2, ← smul_smul, ← smul_smul, ← smul_add,
      circleVec_cone_sector (A := A) j t, smul_smul]
    congr 1
    field_simp
    rw [← hcdef]
    field_simp
  have hinner : (inner ℝ (rayPt K A j t) (nrm K A j) : ℝ) = dd K A j := by
    rw [rayPt, real_inner_smul_left, ← hcdef]
    field_simp
  rw [← hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_vtx_nrm_left, inner_vtx_nrm_right] at hinner
  have hab1 : a + b = 1 := by
    have : (a + b) * dd K A j = 1 * dd K A j := by rw [one_mul, add_mul]; linarith
    exact mul_right_cancel₀ hd.ne' this
  exact ⟨a, b, ha, hb, hab1, hcomb⟩
theorem exists_ball_subset_polySet (h0 : (0 : Point2) ∈ interior (K : Set Point2)) :
    ∃ ε > 0, Metric.ball (0 : Point2) ε ⊆ polySet K A := by
  classical
  have hmpos := A.m_pos
  have hne : (Finset.univ : Finset (Fin A.m)).Nonempty := by
    have : Nonempty (Fin A.m) := ⟨⟨0, hmpos⟩⟩
    exact Finset.univ_nonempty
  set ε : ℝ := Finset.inf' Finset.univ hne
    (fun i : Fin A.m => dd K A (i : ℤ) / ‖nrm K A (i : ℤ)‖) with hεdef
  have hεpos : 0 < ε := by
    rw [hεdef, Finset.lt_inf'_iff]
    intro i _
    have hd := dd_pos h0 (K := K) (A := A) (i : ℤ)
    have hn : 0 < ‖nrm K A (i : ℤ)‖ := norm_pos_iff.2 (nrm_ne_zero h0 _)
    positivity
  refine ⟨ε, hεpos, ?_⟩
  intro x hx
  rcases eq_or_ne x 0 with rfl | hxne
  · exact zero_mem_polySet
  have hxnorm : ‖x‖ < ε := by
    have := Metric.mem_ball.1 hx
    simpa [dist_zero_right] using this
  obtain ⟨t, htmem, hxt⟩ := exists_angle x (A.θ 0)
  obtain ⟨j, hj0, hjm, hj1, hj2⟩ := A.exists_index_mem_range t htmem
  have hc := inner_circleVec_nrm_pos h0 hj1 hj2.le
  have hd := dd_pos h0 (K := K) (A := A) j
  have hn : 0 < ‖nrm K A j‖ := norm_pos_iff.2 (nrm_ne_zero h0 _)
  have hle : ε ≤ dd K A j / ‖nrm K A j‖ := by
    have hlt : j.toNat < A.m := by omega
    have := Finset.inf'_le (s := (Finset.univ : Finset (Fin A.m)))
      (fun i : Fin A.m => dd K A (i : ℤ) / ‖nrm K A (i : ℤ)‖)
      (b := (⟨j.toNat, hlt⟩ : Fin A.m)) (Finset.mem_univ _)
    have hcast : (((⟨j.toNat, hlt⟩ : Fin A.m) : ℤ)) = j := by
      simp [Int.toNat_of_nonneg hj0]
    rw [hcast] at this
    exact this
  have hcs : (inner ℝ (circleVec t) (nrm K A j) : ℝ) ≤ ‖nrm K A j‖ := by
    have h := real_inner_le_norm (circleVec t) (nrm K A j)
    simpa using h
  have hxc : ‖x‖ * (inner ℝ (circleVec t) (nrm K A j) : ℝ) ≤ dd K A j := by
    have h1 : ‖x‖ * (inner ℝ (circleVec t) (nrm K A j) : ℝ) ≤ ‖x‖ * ‖nrm K A j‖ :=
      mul_le_mul_of_nonneg_left hcs (norm_nonneg x)
    have h2 : ‖x‖ * ‖nrm K A j‖ ≤ ε * ‖nrm K A j‖ :=
      mul_le_mul_of_nonneg_right hxnorm.le hn.le
    have h3 : ε * ‖nrm K A j‖ ≤ dd K A j := by
      rw [le_div_iff₀ hn] at hle
      exact hle
    linarith
  set μ : ℝ := dd K A j / (inner ℝ (circleVec t) (nrm K A j) : ℝ) with hμdef
  have hμpos : 0 < μ := by rw [hμdef]; positivity
  have hxμ : ‖x‖ ≤ μ := by
    rw [hμdef, le_div_iff₀ hc]
    exact hxc
  have hray : rayPt K A j t = μ • circleVec t := rfl
  have hmem : rayPt K A j t ∈ polySet K A :=
    edge_subset_polySet j (rayPt_mem_edge h0 hj1 hj2.le)
  have hxeq : x = (‖x‖ / μ) • rayPt K A j t + (1 - ‖x‖ / μ) • (0 : Point2) := by
    rw [hray, smul_zero, add_zero, smul_smul]
    rw [div_mul_cancel₀ _ hμpos.ne']
    exact hxt
  rw [hxeq]
  refine convex_polySet hmem zero_mem_polySet (by positivity) ?_ (by ring)
  have : ‖x‖ / μ ≤ 1 := by
    rw [div_le_one hμpos]
    exact hxμ
  linarith
theorem zero_mem_interior_polySet (h0 : (0 : Point2) ∈ interior (K : Set Point2)) :
    (0 : Point2) ∈ interior (polySet K A) := by
  obtain ⟨ε, hε, hsub⟩ := exists_ball_subset_polySet h0
  exact mem_interior.2 ⟨Metric.ball 0 ε, hsub, Metric.isOpen_ball, Metric.mem_ball_self hε⟩
def polyBody (K : Body) (A : AngleSystem) (h0 : (0 : Point2) ∈ interior (K : Set Point2)) :
    Body where
  carrier := polySet K A
  convex' := convex_polySet
  isCompact' := isCompact_polySet
  interior_nonempty' := ⟨0, zero_mem_interior_polySet h0⟩
end HumanVerification.CauchyCrofton


