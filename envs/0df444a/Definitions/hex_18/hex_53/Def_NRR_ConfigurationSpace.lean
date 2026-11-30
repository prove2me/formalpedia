-- Prove2me | Definitions.hex_18.hex_53.Def_NRR_ConfigurationSpace
-- name    : NRR_ConfigurationSpace
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T13:11:41.505048+00:00
-- url     : https://prove2.me/theorems/185316ba-f900-54bb-9372-5f6de59b41c9
-- title:
--   Configuration Space
-- statement:
--   Definitions and structural lemmas for Configuration Space, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/ConfigurationSpace.lean

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Theorems.hex_dc.hex_9b.Thm_NRR_Geometry_ConvexBody_closure_eq
import Theorems.hex_cd.hex_d2.Thm_NRR_Geometry_ConvexBody_coe_mk
import Theorems.hex_01.hex_70.Thm_NRR_Geometry_ConvexBody_ext
import Theorems.hex_4c.hex_6a.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_carrier
import Theorems.hex_9f.hex_19.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_id
import Theorems.hex_64.hex_64.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_symm
import Theorems.hex_aa.hex_2e.Thm_NRR_Geometry_ConvexBody_mem_carrier
import Theorems.hex_81.hex_90.Thm_NRR_Geometry_ConvexBody_mem_coe
import Theorems.hex_e9.hex_a3.Thm_NRR_Geometry_ConvexBody_mem_imageLinearEquiv
import Theorems.hex_24.hex_54.Thm_NRR_Geometry_ConvexBody_mem_preimageLinearEquiv
import Theorems.hex_7e.hex_74.Thm_NRR_Geometry_ConvexBody_mem_scalePos
import Theorems.hex_54.hex_ae.Thm_NRR_Geometry_ConvexBody_preimageLinearEquiv_carrier
import Theorems.hex_d1.hex_97.Thm_NRR_Geometry_ConvexBody_scalePos_carrier
import Theorems.hex_58.hex_c1.Thm_NRR_Geometry_ConvexBody_scalePos_one
import Theorems.hex_c7.hex_0b.Thm_NRR_Geometry_ConvexBody_supportFunction_scalePos
import Theorems.hex_b9.hex_cb.Thm_NRR_Geometry_ConvexBody_supportFunction_smul_direction_of_nonneg
import Theorems.hex_60.hex_88.Thm_NRR_Geometry_ConvexBody_supportFunction_translate
import Theorems.hex_61.hex_b9.Thm_NRR_Geometry_ConvexBody_supportFunction_zero_direction
import Theorems.hex_e9.hex_5c.Thm_NRR_Geometry_ConvexBody_toMathlib_carrier
import Theorems.hex_a3.hex_85.Thm_NRR_Geometry_ConvexBody_widthFunction_def
import Theorems.hex_64.hex_2c.Thm_NRR_Geometry_ConvexBody_widthFunction_neg
import Theorems.hex_49.hex_5e.Thm_NRR_Geometry_ConvexBody_widthFunction_zero
import Theorems.hex_95.hex_d4.Thm_NRR_Geometry_circleVec_one_coord
import Theorems.hex_4f.hex_5c.Thm_NRR_Geometry_circleVec_zero_coord
import Theorems.hex_3a.hex_41.Thm_NRR_Geometry_norm_circleVec
import Theorems.hex_a8.hex_8f.Thm_NRR_SolidConvexBody_coe_ofConvexBody
attribute [local ext] NRR.Geometry.ConvexBody.ext
attribute [local simp] NRR.Geometry.ConvexBody.closure_eq
attribute [local simp] NRR.Geometry.ConvexBody.coe_mk
attribute [local simp] NRR.Geometry.ConvexBody.imageLinearEquiv_carrier
attribute [local simp] NRR.Geometry.ConvexBody.imageLinearEquiv_id
attribute [local simp] NRR.Geometry.ConvexBody.imageLinearEquiv_symm
attribute [local simp] NRR.Geometry.ConvexBody.mem_carrier
attribute [local simp] NRR.Geometry.ConvexBody.mem_coe
attribute [local simp] NRR.Geometry.ConvexBody.mem_imageLinearEquiv
attribute [local simp] NRR.Geometry.ConvexBody.mem_preimageLinearEquiv
attribute [local simp] NRR.Geometry.ConvexBody.mem_scalePos
attribute [local simp] NRR.Geometry.ConvexBody.preimageLinearEquiv_carrier
attribute [local simp] NRR.Geometry.ConvexBody.scalePos_carrier
attribute [local simp] NRR.Geometry.ConvexBody.scalePos_one
attribute [local simp] NRR.Geometry.ConvexBody.supportFunction_scalePos
attribute [local simp] NRR.Geometry.ConvexBody.supportFunction_smul_direction_of_nonneg
attribute [local simp] NRR.Geometry.ConvexBody.supportFunction_translate
attribute [local simp] NRR.Geometry.ConvexBody.supportFunction_zero_direction
attribute [local simp] NRR.Geometry.ConvexBody.toMathlib_carrier
attribute [local simp] NRR.Geometry.ConvexBody.widthFunction_def
attribute [local simp] NRR.Geometry.ConvexBody.widthFunction_neg
attribute [local simp] NRR.Geometry.ConvexBody.widthFunction_zero
attribute [local simp] NRR.Geometry.circleVec_one_coord
attribute [local simp] NRR.Geometry.circleVec_zero_coord
attribute [local simp] NRR.Geometry.norm_circleVec
attribute [local simp] NRR.SolidConvexBody.coe_ofConvexBody


set_option autoImplicit true
open NRR
namespace NRR
def Config (n : ℕ) : Type := {p : Fin n → E2 // Function.Injective p}
namespace Config
def pts {n : ℕ} (p : Config n) : Fin n → E2 := p.1
end Config
noncomputable instance (n : ℕ) : MetricSpace (Config n) :=
  MetricSpace.induced Config.pts (fun _ _ h => Subtype.ext h) inferInstance
namespace Config
def toFun {n : ℕ} (s : Config n) : Fin n → E2 := s.pts
@[simp] theorem toFun_apply {n : ℕ} (s : Config n) (i : Fin n) : s.toFun i = s.pts i := rfl
theorem injective {n : ℕ} (s : Config n) : Function.Injective s.pts := s.2
theorem injective_pts {n : ℕ} (s : Config n) : Function.Injective s.pts := s.2
def relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : Config n) : Config n :=
  ⟨fun i => s.pts (σ.symm i), s.injective_pts.comp σ.symm.injective⟩
@[simp] theorem relabel_pts {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : Config n) (i : Fin n) :
    (relabel σ s).pts i = s.pts (σ.symm i) := rfl
@[simp] theorem relabel_one {n : ℕ} (s : Config n) : relabel 1 s = s := by
  apply Subtype.ext
  funext i
  rfl
theorem relabel_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (s : Config n) :
    relabel (σ * τ) s = relabel σ (relabel τ s) := by
  apply Subtype.ext
  funext i
  simp only [relabel, pts]
  rfl
instance permAction (n : ℕ) : MulAction (Equiv.Perm (Fin n)) (Config n) where
  smul σ s := relabel σ s
  one_smul s := relabel_one s
  mul_smul σ τ s := relabel_mul σ τ s
end Config
end NRR


