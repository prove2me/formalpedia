-- Prove2me | Definitions.hex_14.hex_e3.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionMap
-- name    : GroundTheory_GlobalFields_ComplexMultiplication_ReductionMap
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T13:12:03.958819+00:00
-- url     : https://prove2.me/theorems/14e3e8a6-8ae6-5411-8398-423d258ff6bd
-- title:
--   Reduction Map
-- statement:
--   Definitions and structural lemmas for Reduction Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ReductionMap.lean

import Mathlib
import Definitions.hex_63.hex_a9.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionPoints
import Definitions.hex_b6.hex_19.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionGauss
import Definitions.hex_2f.hex_b6.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_ReductionTorsion
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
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
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom


set_option autoImplicit false
namespace GroundTheory.Global
noncomputable section
open IsLocalRing GroundTheory.Arith.Abelian WeierstrassCurve.Affine
section PointMap
variable {F L : Type*} [Field F] [Field L] [DecidableEq F] [DecidableEq L] (f : F →+* L)
  (V : WeierstrassCurve F)
def pointMapRing : V.toAffine.Point →+ (V.map f).toAffine.Point :=
  letI := f.toAlgebra
  Point.map (W' := V) (Algebra.ofId F L)
end PointMap
section Functorial
variable {𝒪₁ 𝒪₂ : Type*} [CommRing 𝒪₁] [IsDomain 𝒪₁] [IsDiscreteValuationRing 𝒪₁]
  [CommRing 𝒪₂] [IsDomain 𝒪₂] [IsDiscreteValuationRing 𝒪₂]
  (K₁ K₂ : Type*) [Field K₁] [Field K₂] [Algebra 𝒪₁ K₁] [IsFractionRing 𝒪₁ K₁] [Algebra 𝒪₂ K₂]
  [IsFractionRing 𝒪₂ K₂] {f : 𝒪₁ →+* 𝒪₂} [IsLocalHom f] {σ : K₁ →+* K₂}
  (hσ : σ.comp (algebraMap 𝒪₁ K₁) = (algebraMap 𝒪₂ K₂).comp f) (W : WeierstrassCurve 𝒪₁)
include hσ in
theorem map_curveK_eq :
    (W.map (algebraMap 𝒪₁ K₁)).map σ = (W.map f).map (algebraMap 𝒪₂ K₂) := by
  rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map, hσ]
theorem map_curveRed_eq :
    (W.map (residue 𝒪₁)).map (ResidueField.map f) = (W.map f).map (residue 𝒪₂) := by
  rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map, ResidueField.map_comp_residue]
variable [W.IsElliptic] [DecidableEq K₁] [DecidableEq K₂] [DecidableEq (ResidueField 𝒪₁)]
  [DecidableEq (ResidueField 𝒪₂)]
end Functorial
section FF
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W W' : WeierstrassCurve 𝒪)
abbrev gaussCurve : WeierstrassCurve (gaussRing W) := W'.map (algebraMap 𝒪 (gaussRing W))
theorem gaussCurve_map_functionField :
    (gaussCurve W W').map (algebraMap (gaussRing W) (W.baseChange K).toAffine.FunctionField) =
      (W'.baseChange K).baseChange (W.baseChange K).toAffine.FunctionField := by
  show W'.map ((algebraMap (gaussRing W) _).comp (algebraMap 𝒪 (gaussRing W))) =
    W'.map ((algebraMap K _).comp (algebraMap 𝒪 K))
  rw [← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_eq]
theorem gaussCurve_map_residue :
    ((gaussCurve W W').map (residue (gaussRing W))).map (gaussResidue W) =
      (W'.map (residue 𝒪)).baseChange (W.map (residue 𝒪)).toAffine.FunctionField := by
  simp only [gaussCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
  congr 1
  ext c
  simp [gaussResidue_residue_algebraMap, ← IsScalarTower.algebraMap_apply]
variable [W'.IsElliptic]
def reduceFF : ((W'.baseChange K).baseChange (W.baseChange K).toAffine.FunctionField).toAffine.Point →+
    ((W'.map (residue 𝒪)).baseChange (W.map (residue 𝒪)).toAffine.FunctionField).toAffine.Point :=
  haveI : DecidableEq (ResidueField (gaussRing W)) := Classical.decEq _
  (pointCongr (gaussCurve_map_residue W W')).toAddMonoidHom.comp
    ((pointMapRing (gaussResidue W) _).comp
      ((reductionHom (W.baseChange K).toAffine.FunctionField (gaussCurve W W')).comp
        (pointCongr (gaussCurve_map_functionField K W W').symm).toAddMonoidHom))
end FF
end
end GroundTheory.Global


