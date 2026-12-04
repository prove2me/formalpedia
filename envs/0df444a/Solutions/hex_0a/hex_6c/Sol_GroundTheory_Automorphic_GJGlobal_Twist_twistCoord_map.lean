-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.Twist.twistCoord_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:31:43.70534+00:00
-- url     : https://prove2.me/submissions/4e7d4e27-cce0-4137-b4eb-c4e60c4e0231

import Mathlib
import Definitions.hex_a1.hex_81.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalModulus
import Definitions.hex_d3.hex_53.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixSchwartz
import Definitions.hex_6f.hex_e9.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalPoisson

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJGlobal
open NumberField NumberField.mixedEmbedding IsDedekindDomain MeasureTheory Measure Matrix
  GroundTheory.Global GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.GJMatrix
  GroundTheory.Automorphic.GJGlobal.Modulus
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 1000
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open GroundTheory.Automorphic.GJGlobal.Twist
namespace GroundTheory.Automorphic.GJGlobal.Twist
theorem _root_.solution {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (A B : Matrix (Fin n) (Fin n) R) (z : Fin n × Fin n → R) :
    (fun p => f (twistCoord A B z p)) = twistCoord (A.map f) (B.map f) (fun p => f (z p)) := by
  have h : (A * Matrix.of (fun i j => z (i, j)) * B).map f =
      A.map f * Matrix.of (fun i j => f (z (i, j))) * B.map f := by
    rw [Matrix.map_mul, Matrix.map_mul]
    rfl
  funext p
  exact congrFun (congrFun h p.1) p.2
end GroundTheory.Automorphic.GJGlobal.Twist
