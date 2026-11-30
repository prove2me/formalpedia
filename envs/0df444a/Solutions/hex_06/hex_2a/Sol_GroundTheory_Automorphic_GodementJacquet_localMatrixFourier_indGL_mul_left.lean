-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.localMatrixFourier_indGL_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:42:10.196077+00:00
-- url     : https://prove2.me/submissions/b01e5479-11ce-47e9-89d1-f7e2e8af3d74

import Mathlib
import Definitions.hex_2e.hex_c4.Def_GroundTheory_AutomorphicForms_GL2_GJFEHeightsilinear
import Definitions.hex_70.hex_91.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlockPoint
import Theorems.hex_ab.hex_75.Thm_GroundTheory_Automorphic_GodementJacquet_localMatrixFourier_comp_mul_right
import Theorems.hex_75.hex_2c.Thm_GroundTheory_Automorphic_GodementJacquet_modulus_det_eq_one
import Theorems.hex_64.hex_42.Thm_GroundTheory_Automorphic_GodementJacquet_indGL_mul_right
import Theorems.hex_db.hex_43.Thm_GroundTheory_Automorphic_GodementJacquet_RatFE_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open GLnLocal MeasureTheory Measure GJMatrix
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m : ℕ}
variable [MeasurableSpace (GL (Fin m) F)] [BorelSpace (GL (Fin m) F)]
variable [MeasurableSpace F] [BorelSpace F]
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution {ψ : AddChar F Circle} {K : Subgroup (GL (Fin m) F)}
    (hK : K ≤ integralGL F m) {k : GL (Fin m) F} (hk : k ∈ K) (W : Matrix (Fin m) (Fin m) F) :
    localMatrixFourier ψ (indGL (K : Set (GL (Fin m) F))) ((k : Matrix (Fin m) (Fin m) F) * W) =
      localMatrixFourier ψ (indGL (K : Set (GL (Fin m) F))) W := by
  have h := localMatrixFourier_comp_mul_right (ψ := ψ) (indGL (K : Set (GL (Fin m) F))) k⁻¹ W
  rw [inv_inv, modulus_det_eq_one (hK (K.inv_mem hk)), NNReal.coe_one, one_pow, inv_one,
    one_smul] at h
  rw [← h]
  congr 1
  funext Z
  exact indGL_mul_right (K.inv_mem hk) Z
end GroundTheory.Automorphic.GodementJacquet
