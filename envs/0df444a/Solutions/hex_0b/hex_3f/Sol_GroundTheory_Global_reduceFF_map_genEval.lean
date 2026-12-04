-- Prove2me | solution 1 for GroundTheory.Global.reduceFF_map_genEval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T13:19:50.725409+00:00
-- url     : https://prove2.me/submissions/ea6aa65f-2f83-4f56-ba33-b02930028a72

import Mathlib
import Definitions.hex_b0.hex_29.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionIsogeny
import Definitions.hex_cd.hex_e5.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionComp
import Theorems.hex_ee.hex_57.Thm_GroundTheory_Global_reduceFF_some
import Theorems.hex_d7.hex_40.Thm_GroundTheory_Global_xOf_pointCongr
import Theorems.hex_0c.hex_b6.Thm_GroundTheory_Global_yOf_pointCongr
import Theorems.hex_fb.hex_03.Thm_GroundTheory_Global_pointCongr_eq_zero_iff
import Theorems.hex_30.hex_5c.Thm_GroundTheory_Global_xOf_pointMapRing
import Theorems.hex_56.hex_b5.Thm_GroundTheory_Global_yOf_pointMapRing
import Theorems.hex_d3.hex_be.Thm_GroundTheory_Global_pointMapRing_eq_zero_iff
import Theorems.hex_d7.hex_4f.Thm_GroundTheory_Global_point_ext_xy
import Theorems.hex_56.hex_7b.Thm_GroundTheory_Global_gaussResidue_comp_residueField_map
import Theorems.hex_86.hex_13.Thm_GroundTheory_Arith_Abelian_pointCongr_some
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
import Theorems.hex_2e.hex_14.Thm_GroundTheory_Global_fieldEvalRed_algebraMap
import Theorems.hex_46.hex_eb.Thm_GroundTheory_Global_fieldEvalRed_genX
import Theorems.hex_b0.hex_2b.Thm_GroundTheory_Global_fieldEvalRed_genY
import Theorems.hex_b3.hex_53.Thm_GroundTheory_Global_map_eq_pointCongr_pointMapRing
import Theorems.hex_cf.hex_cf.Thm_GroundTheory_Global_pointCongr_pointCongr
import Theorems.hex_67.hex_34.Thm_GroundTheory_Global_reducePoint_genEval
import Theorems.hex_77.hex_49.Thm_GroundTheory_Global_reductionHom_apply
import Theorems.hex_6a.hex_f6.Thm_GroundTheory_Global_ringHom_ext_functionField
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.Abelian.xOf_neg
attribute [local simp] GroundTheory.Arith.Abelian.xOf_some
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom



set_option autoImplicit false
open GroundTheory GroundTheory.Global
noncomputable section
open IsLocalRing Polynomial WeierstrassCurve.Affine GroundTheory.Arith.Abelian
open scoped Polynomial.Bivariate
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)
variable (W' W'' : WeierstrassCurve 𝒪) [W'.IsElliptic] [W''.IsElliptic]
set_option maxHeartbeats 1000000
namespace GroundTheory.Global
theorem _root_.solution
    {R : ((W'.baseChange K).baseChange (W.baseChange K).toAffine.FunctionField).toAffine.Point}
    (hR : IsGenPt (W'.baseChange K) R) (hR' : IsGenPt (W'.map (residue 𝒪)) (reduceFF K W W' R))
    (Q : ((W''.baseChange K).baseChange (W'.baseChange K).toAffine.FunctionField).toAffine.Point) :
    reduceFF K W W'' (Point.map (genEval (W'.baseChange K) R hR) Q) =
      Point.map (genEval (W'.map (residue 𝒪)) _ hR') (reduceFF K W' W'' Q) := by
  haveI : DecidableEq (ResidueField (gaussRing W)) := Classical.decEq _
  have e := gaussCurve_map_functionField K W W'
  have hne : reducePoint (W.baseChange K).toAffine.FunctionField (gaussCurve W W')
      (pointCongr e.symm R) ≠ 0 := by
    intro h0
    apply isGenPt_ne_zero _ hR'
    simp only [reduceFF, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, reductionHom_apply]
    erw [h0]
    rw [map_zero, map_zero]
  obtain ⟨x, y, h₀, hP⟩ := exists_integral_of_reducePoint_ne_zero _ _ hne
  have hRe : R = pointCongr e (Point.some _ _ h₀) := by
    rw [← hP, pointCongr_pointCongr]; rfl
  obtain ⟨h, hRs⟩ : ∃ h, R = Point.some (algebraMap (gaussRing W) _ x)
      (algebraMap (gaussRing W) _ y) h := by
    rw [hRe, pointCongr_some]; exact ⟨_, rfl⟩
  subst hRs
  obtain ⟨h', e'⟩ := reduceFF_some K W W' h
  have hR'' : IsGenPt (W'.map (residue 𝒪)) (Point.some _ _ h') := e' ▸ hR'
  rw [genEval_congr _ e' hR' hR'']
  set j := algebraMap 𝒪 (gaussRing W)
  have hjM : ∀ c : 𝒪, algebraMap K (W.baseChange K).toAffine.FunctionField (algebraMap 𝒪 K c) =
      algebraMap (gaussRing W) (W.baseChange K).toAffine.FunctionField (j c) := fun c => by
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have hxy : (W'.map j).toAffine.Equation x y := by
    have h₁ : ((W'.map j).map (algebraMap _ (W.baseChange K).toAffine.FunctionField)).toAffine.Equation
        (algebraMap _ _ x) (algebraMap _ _ y) := by
      rw [← map_baseChange_eq_map_of K W' j _ hjM]; exact h.1
    exact (WeierstrassCurve.Affine.map_equation (W'.map j).toAffine
      (IsFractionRing.injective _ (W.baseChange K).toAffine.FunctionField) x y).mp h₁
  have hx : Function.Injective (eval₂RingHom (ResidueField.map j) (residue _ x)) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hp0
    have hT : Transcendental (ResidueField 𝒪) (gaussResidue W (residue _ x)) := hR''
    apply hT
    refine ⟨p, hp0, ?_⟩
    have key : aeval (gaussResidue W (residue _ x)) p =
        gaussResidue W (eval₂RingHom (ResidueField.map j) (residue _ x) p) := by
      rw [aeval_def, coe_eval₂RingHom, Polynomial.hom_eval₂, gaussResidue_comp_residueField_map]
    rw [key, hp, map_zero]
  have hring : (gaussResidue W).comp (fieldEvalRed W' j hxy hx) =
      (genEval (W'.map (residue 𝒪)) _ hR'').toRingHom := by
    apply ringHom_ext_functionField
    · intro c
      rw [RingHom.comp_apply, fieldEvalRed_algebraMap, ← RingHom.comp_apply,
        gaussResidue_comp_residueField_map]
      exact ((genEval _ _ hR'').commutes c).symm
    · rw [RingHom.comp_apply, fieldEvalRed_genX, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        genEval_genX]
      rfl
    · rw [RingHom.comp_apply, fieldEvalRed_genY, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        genEval_genY]
      rfl
  have main := reducePoint_genEval (K := K) (W := W') (W' := W'') (j := j)
    (M := (W.baseChange K).toAffine.FunctionField) (hxy := hxy) (hx := hx) hjM h hR Q
  have main' : reducePoint (W.baseChange K).toAffine.FunctionField (gaussCurve W W'')
      (pointCongr (gaussCurve_map_functionField K W W'').symm
        (Point.map (genEval (W'.baseChange K) _ hR) Q)) =
      pointCongr (map_fieldEvalRed_eq W' W'' j hxy hx)
        (pointMapRing (fieldEvalRed W' j hxy hx) _ (reduceFF K W' W'' Q)) := main
  have hL : reduceFF K W W'' (Point.map (genEval (W'.baseChange K) _ hR) Q) =
      pointCongr (gaussCurve_map_residue W W'') (pointMapRing (gaussResidue W) _
        (reducePoint (W.baseChange K).toAffine.FunctionField (gaussCurve W W'')
          (pointCongr (gaussCurve_map_functionField K W W'').symm
            (Point.map (genEval (W'.baseChange K) _ hR) Q)))) := by
    simp only [reduceFF, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, reductionHom_apply]
    rfl
  rw [hL, main']
  have hf := DFunLike.congr_fun hring
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hf
  apply point_ext_xy
  · rw [pointCongr_eq_zero_iff, pointMapRing_eq_zero_iff, pointCongr_eq_zero_iff,
      pointMapRing_eq_zero_iff, map_eq_pointCongr_pointMapRing, pointCongr_eq_zero_iff,
      pointMapRing_eq_zero_iff]
  · rw [xOf_pointCongr, xOf_pointMapRing, xOf_pointCongr, xOf_pointMapRing, hf,
      map_eq_pointCongr_pointMapRing, xOf_pointCongr, xOf_pointMapRing]
    rfl
  · rw [yOf_pointCongr, yOf_pointMapRing, yOf_pointCongr, yOf_pointMapRing, hf,
      map_eq_pointCongr_pointMapRing, yOf_pointCongr, yOf_pointMapRing]
    rfl
end GroundTheory.Global
