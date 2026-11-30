-- Prove2me | Definitions.hex_6f.hex_39.Def_CompanionTheory_AutomorphicTheory_UnitriangularMeasure_AdeleCoordinateMeasure_EllipticTorusNorm
-- name    : CompanionTheory_AutomorphicTheory_UnitriangularMeasure_AdeleCoordinateMeasure_EllipticTorusNorm
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T11:33:25.008993+00:00
-- url     : https://prove2.me/theorems/6f3976c1-479b-54a3-93e1-c311db4b9993
-- title:
--   Elliptic Torus Norm
-- statement:
--   Definitions and structural lemmas for Elliptic Torus Norm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/UnitriangularMeasure/AdeleCoordinateMeasure/EllipticTorusNorm.lean

import Mathlib
import Definitions.hex_96.hex_71.Def_CompanionTheory_AutomorphicTheory_UnitriangularMeasure_AdeleCoordinateMeasure_GJGlobalModulus
import Definitions.hex_39.hex_95.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms_BaseChange
import Definitions.hex_9f.hex_00.Def_GroundTheory_GlobalFields_TateThesis_AdeleScaling
import Theorems.hex_43.hex_22.Thm_GroundTheory_Global_AdeleBaseChange_isModuleTopology_adeleRing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Automorphic
open NumberField IsDedekindDomain MeasureTheory Measure Matrix GroundTheory.Global
  GroundTheory.Global.AdeleBaseChange GroundTheory.Automorphic.GJMatrix
open scoped NumberField.AdeleRing ENNReal NNReal
noncomputable section
namespace EllipticTorus
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable (K L) in

def adeleCoordEquiv : 𝔸[L] ≃ₗ[𝔸[K]] (Fin (Module.finrank K L) → 𝔸[K]) :=
  (adeleBasis (Module.finBasis K L)).equivFun
theorem continuous_adeleCoordEquiv : Continuous (adeleCoordEquiv K L) := by
  have := isModuleTopology_adeleRing (K := K) (L := L)
  exact IsModuleTopology.continuous_of_linearMap (adeleCoordEquiv K L).toLinearMap
theorem continuous_adeleCoordEquiv_symm : Continuous (adeleCoordEquiv K L).symm := by
  have := isModuleTopology_adeleRing (K := K) (L := L)
  exact IsModuleTopology.continuous_of_linearMap (adeleCoordEquiv K L).symm.toLinearMap
variable (K L) in

def adeleCoordHomeomorph : 𝔸[L] ≃ₜ (Fin (Module.finrank K L) → 𝔸[K]) where
  toEquiv := (adeleCoordEquiv K L).toEquiv
  continuous_toFun := continuous_adeleCoordEquiv
  continuous_invFun := continuous_adeleCoordEquiv_symm
def mulMatrixGL (x : (𝔸[L])ˣ) : GL (Fin (Module.finrank K L)) 𝔸[K] where
  val := (Algebra.leftMulMatrix (adeleBasis (Module.finBasis K L)) (x : 𝔸[L]))ᵀ
  inv := (Algebra.leftMulMatrix (adeleBasis (Module.finBasis K L)) ((x⁻¹ : (𝔸[L])ˣ) : 𝔸[L]))ᵀ
  val_inv := by
    rw [← Matrix.transpose_mul, ← map_mul, Units.inv_mul, map_one, Matrix.transpose_one]
  inv_val := by
    rw [← Matrix.transpose_mul, ← map_mul, Units.mul_inv, map_one, Matrix.transpose_one]
variable (K L) in

def coordMeasure : Measure 𝔸[L] :=
  (adeleMeasurePi K (ι := Fin (Module.finrank K L))).map (adeleCoordEquiv K L).symm
instance isAddHaarMeasure_coordMeasure : (coordMeasure K L).IsAddHaarMeasure :=
  isAddHaarMeasure_map _ (adeleCoordEquiv K L).symm.toLinearMap.toAddMonoidHom
    continuous_adeleCoordEquiv_symm (adeleCoordEquiv K L).symm.surjective
    (adeleCoordHomeomorph K L).symm.isClosedEmbedding.tendsto_cocompact
end EllipticTorus
end
end GroundTheory.Automorphic


