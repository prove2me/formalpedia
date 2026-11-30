-- Prove2me | Definitions.hex_ff.hex_a9.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionRespectsAdd
-- name    : GroundTheory_GlobalFields_ComplexMultiplication_ReductionRespectsAdd
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T13:43:45.191191+00:00
-- url     : https://prove2.me/theorems/ffa979a8-244a-530c-bdb5-44590bcde81d
-- title:
--   Reduction Respects Add
-- statement:
--   Definitions and structural lemmas for Reduction Respects Add, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ReductionRespectsAdd.lean

import Mathlib
import Definitions.hex_08.hex_cc.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionEval
import Definitions.hex_d2.hex_9d.Def_GroundTheory_GlobalFields_ComplexMultiplication_RespectsAddUniversal
import Definitions.hex_9d.hex_27.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChange
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
import Theorems.hex_14.hex_13.Thm_GroundTheory_Global_ffCongr_algebraMap
import Theorems.hex_46.hex_15.Thm_GroundTheory_Global_ffMap_algebraMap
import Theorems.hex_52.hex_93.Thm_GroundTheory_Global_gaussResidue_residue_algebraMap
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
namespace GroundTheory.Global
noncomputable section
open IsLocalRing Polynomial WeierstrassCurve.Affine GroundTheory.Arith.Abelian
open scoped Polynomial.Bivariate
section Push
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (W : WeierstrassCurve 𝒪)
def pushField : ResidueField (gaussRing (gaussCurve W W)) →+* univField (W.map (residue 𝒪)) :=
  (ffCongr (gaussCurve_map_residue W W)).toRingHom.comp
    ((ffMap (gaussResidue W) ((gaussCurve W W).map (residue (gaussRing W)))).comp
      (gaussResidue (gaussCurve W W)))
theorem pushField_residue_algebraMap (g : gaussRing W) :
    pushField W (residue _ (algebraMap (gaussRing W) (gaussRing (gaussCurve W W)) g)) =
      algebraMap (W.map (residue 𝒪)).toAffine.FunctionField _ (gaussResidue W (residue _ g)) := by
  rw [pushField, RingHom.comp_apply, RingHom.comp_apply, gaussResidue_residue_algebraMap,
    ffMap_algebraMap]
  exact ffCongr_algebraMap _ _
end Push
section Main
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)
abbrev liftField : Type _ :=
  ((gaussCurve W W).baseChange (W.baseChange K).toAffine.FunctionField).toAffine.FunctionField
abbrev liftJ : 𝒪 →+* gaussRing (gaussCurve W W) :=
  (algebraMap (gaussRing W) (gaussRing (gaussCurve W W))).comp (algebraMap 𝒪 (gaussRing W))
theorem liftJ_algebraMap (c : 𝒪) :
    algebraMap K (liftField K W) (algebraMap 𝒪 K c) =
      algebraMap (gaussRing (gaussCurve W W)) (liftField K W) (liftJ W c) := by
  rw [RingHom.comp_apply,
    ← IsScalarTower.algebraMap_apply (gaussRing W) (gaussRing (gaussCurve W W)) (liftField K W),
    IsScalarTower.algebraMap_apply (gaussRing W) (W.baseChange K).toAffine.FunctionField
      (liftField K W),
    ← IsScalarTower.algebraMap_apply 𝒪 (gaussRing W) (W.baseChange K).toAffine.FunctionField,
    IsScalarTower.algebraMap_apply 𝒪 K (W.baseChange K).toAffine.FunctionField,
    ← IsScalarTower.algebraMap_apply K _ (liftField K W)]
theorem pushField_comp_residueField_map :
    (pushField W).comp (ResidueField.map (liftJ W)) =
      algebraMap (ResidueField 𝒪) (univField (W.map (residue 𝒪))) := by
  refine RingHom.ext fun c => ?_
  obtain ⟨c, rfl⟩ := residue_surjective c
  rw [RingHom.comp_apply, ResidueField.map_residue, RingHom.comp_apply,
    pushField_residue_algebraMap, gaussResidue_residue_algebraMap,
    ← IsScalarTower.algebraMap_apply]
theorem pushCurve_eq (V : WeierstrassCurve 𝒪) :
    ((V.map (liftJ W)).map (residue _)).map (pushField W) =
      (V.map (residue 𝒪)).baseChange (univField (W.map (residue 𝒪))) := by
  show V.map (((pushField W).comp (residue _)).comp (liftJ W)) =
    V.map ((algebraMap (ResidueField 𝒪) _).comp (residue 𝒪))
  have h : ((pushField W).comp (residue _)).comp (liftJ W) =
      (algebraMap (ResidueField 𝒪) (univField (W.map (residue 𝒪)))).comp (residue 𝒪) := by
    rw [← pushField_comp_residueField_map, RingHom.comp_assoc, RingHom.comp_assoc,
      ResidueField.map_comp_residue]
  rw [h]
variable [DecidableEq (ResidueField (gaussRing (gaussCurve W W)))]
def pushPt (V : WeierstrassCurve 𝒪) :
    ((V.map (liftJ W)).map (residue _)).toAffine.Point →+
      ((V.map (residue 𝒪)).baseChange (univField (W.map (residue 𝒪)))).toAffine.Point :=
  (pointCongr (pushCurve_eq W V)).toAddMonoidHom.comp (pointMapRing (pushField W) _)
def redU (V : WeierstrassCurve 𝒪) [V.IsElliptic] :
    ((V.baseChange K).baseChange (liftField K W)).toAffine.Point →+
      ((V.map (liftJ W)).map (residue _)).toAffine.Point :=
  (reductionHom (liftField K W) (V.map (liftJ W))).comp
    (pointCongr (map_baseChange_eq_map_of K V (liftJ W) (liftField K W)
      (liftJ_algebraMap K W))).toAddMonoidHom
instance isElliptic_baseChange_ring {R : Type*} [CommRing R] (V : WeierstrassCurve R) [V.IsElliptic]
    (A : Type*) [CommRing A] [Algebra R A] : (V.baseChange A).IsElliptic := by
  unfold WeierstrassCurve.baseChange; infer_instance
variable [W.IsElliptic]
def liftPt₁ : ((W.baseChange K).baseChange (liftField K W)).toAffine.Point :=
  Point.map (IsScalarTower.toAlgHom K (W.baseChange K).toAffine.FunctionField (liftField K W))
    (GroundTheory.Arith.Abelian.genericPoint (W.baseChange K))
theorem baseChange_liftField_eq :
    ((gaussCurve W W).baseChange (W.baseChange K).toAffine.FunctionField).baseChange
      (liftField K W) = (W.baseChange K).baseChange (liftField K W) := by
  show W.map (((algebraMap (W.baseChange K).toAffine.FunctionField (liftField K W)).comp
      (algebraMap (gaussRing W) _)).comp (algebraMap 𝒪 (gaussRing W))) =
    W.map ((algebraMap K (liftField K W)).comp (algebraMap 𝒪 K))
  refine congrArg W.map (RingHom.ext fun c => ?_)
  simp only [RingHom.comp_apply]
  rw [← IsScalarTower.algebraMap_apply 𝒪 (gaussRing W) (W.baseChange K).toAffine.FunctionField,
    IsScalarTower.algebraMap_apply 𝒪 K (W.baseChange K).toAffine.FunctionField,
    ← IsScalarTower.algebraMap_apply K _ (liftField K W)]
def liftPt₂ : ((W.baseChange K).baseChange (liftField K W)).toAffine.Point :=
  pointCongr (baseChange_liftField_eq K W)
    (GroundTheory.Arith.Abelian.genericPoint
      ((gaussCurve W W).baseChange (W.baseChange K).toAffine.FunctionField))
end Main
end
end GroundTheory.Global


