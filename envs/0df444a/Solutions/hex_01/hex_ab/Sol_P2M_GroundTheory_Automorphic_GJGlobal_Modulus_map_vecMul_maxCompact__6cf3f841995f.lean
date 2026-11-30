-- Prove2me | solution 1 for P2M_GroundTheory_Automorphic_GJGlobal_Modulus_map_vecMul_maxCompact__6cf3f841995f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:04:09.930929+00:00
-- url     : https://prove2.me/submissions/e9ced192-0ab8-446c-a7eb-64ed12402a3b

import Mathlib
import Definitions.hex_8d.hex_9e.Def_GroundTheory_AutomorphicForms_GL2_IdeleModuleDetOfMemMaxCompact
import Definitions.hex_f8.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixAdelic
import Definitions.hex_cd.hex_c1.Def_GroundTheory_AutomorphicForms_ReductionIwasawa
import Definitions.hex_81.hex_a8.Def_GroundTheory_AutomorphicForms_ReductionHeight
import Definitions.hex_96.hex_71.Def_CompanionTheory_AutomorphicTheory_UnitriangularMeasure_AdeleCoordinateMeasure_GJGlobalModulus
import Theorems.hex_2d.hex_19.Thm_P2M_GroundTheory_Automorphic_GJGlobal_Modulus_measurable_vecMul__6ea791f45fe2
import Theorems.hex_9a.hex_db.Thm_P2M_GroundTheory_Automorphic_GJGlobal_Modulus_isAddHaarMeasure_map_vecMul__512273eebf24
import Theorems.hex_6f.hex_39.Thm_GroundTheory_Automorphic_GJGlobal_Modulus_measurableSet_unitBall
import Theorems.hex_4f.hex_20.Thm_GroundTheory_Automorphic_GJGlobal_Modulus_adeleMeasurePi_unitBall_ne_top
import Theorems.hex_f4.hex_24.Thm_GroundTheory_Automorphic_GJGlobal_Modulus_adeleMeasurePi_unitBall_ne_zero
import Theorems.hex_25.hex_68.Thm_GroundTheory_Automorphic_GJGlobal_Modulus_vecMul_mem_unitBall_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJGlobal GroundTheory.Automorphic.GJGlobal.Modulus
open NumberField IsDedekindDomain MeasureTheory Measure Matrix GroundTheory.Global
  GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.GJMatrix
open scoped NumberField.AdeleRing ENNReal NNReal
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.GJGlobal.Modulus
theorem _root_.solution {k : GL (Fin n) 𝔸[K]}
    (hk : k ∈ (maxCompact : Subgroup (AdelicGLn.AdelicGL K n))) :
    (adeleMeasurePi K).map (fun x => x ᵥ* (k : Matrix (Fin n) (Fin n) 𝔸[K])) =
      adeleMeasurePi K (ι := Fin n) := by
  set ν := (adeleMeasurePi K (ι := Fin n)).map fun x => x ᵥ* (k : Matrix (Fin n) (Fin n) 𝔸[K])
  have : ν.IsAddHaarMeasure := isAddHaarMeasure_map_vecMul' k
  have h := isAddLeftInvariant_eq_smul ν (adeleMeasurePi K (ι := Fin n))
  set c := ν.addHaarScalarFactor (adeleMeasurePi K (ι := Fin n))
  have hS : ν (unitBall : Set (Fin n → 𝔸[K])) = adeleMeasurePi K (unitBall : Set (Fin n → 𝔸[K])) := by
    rw [map_apply (measurable_vecMul' k) measurableSet_unitBall]
    congr 1
    ext x
    exact vecMul_mem_unitBall_iff hk x
  have hc : (c : ℝ≥0∞) = 1 := by
    rw [h, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at hS
    have h1 : (c : ℝ≥0∞) * adeleMeasurePi K (unitBall : Set (Fin n → 𝔸[K])) =
        1 * adeleMeasurePi K (unitBall : Set (Fin n → 𝔸[K])) := by
      rw [one_mul]; exact hS
    exact (ENNReal.mul_left_inj adeleMeasurePi_unitBall_ne_zero adeleMeasurePi_unitBall_ne_top).1 h1
  rw [h]
  rw [show c = 1 from by exact_mod_cast hc, one_smul]
end GroundTheory.Automorphic.GJGlobal.Modulus
