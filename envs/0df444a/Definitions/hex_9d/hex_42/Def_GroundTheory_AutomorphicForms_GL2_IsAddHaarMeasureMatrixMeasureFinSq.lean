-- Prove2me | Definitions.hex_9d.hex_42.Def_GroundTheory_AutomorphicForms_GL2_IsAddHaarMeasureMatrixMeasureFinSq
-- name    : GroundTheory_AutomorphicForms_GL2_IsAddHaarMeasureMatrixMeasureFinSq
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T14:58:39.251796+00:00
-- url     : https://prove2.me/theorems/9d42a045-ebf8-5ca5-aa3c-9cab9606cb14
-- title:
--   Is Add Haar Measure Matrix Measure Fin Sq
-- statement:
--   Definitions and structural lemmas for Is Add Haar Measure Matrix Measure Fin Sq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/IsAddHaarMeasureMatrixMeasureFinSq.lean

import Mathlib
import Definitions.hex_46.hex_b0.Def_GroundTheory_AutomorphicForms_GL2_GJFEDefs
import Definitions.hex_90.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaBlocks
import Definitions.hex_7d.hex_11.Def_GroundTheory_AutomorphicForms_MeasuresGL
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
namespace GroundTheory.Automorphic
namespace GodementJacquet
open Matrix GLnLocal MeasureTheory Measure GJMatrix
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m : ℕ}
variable (F m) in

def tile (j : ℤ) : Set (GL (Fin m) F) := {g | j * m ≤ ordDet g ∧ ordDet g < j * m + m}
variable [MeasurableSpace (GL (Fin m) F)] [BorelSpace (GL (Fin m) F)]
section Null
variable [MeasurableSpace F] [BorelSpace F]
instance isAddHaarMeasure_matrixMeasure_finSq (μ₁ : Measure F) [μ₁.IsAddHaarMeasure] :
    (matrixMeasure (n := Fin m) μ₁).IsAddHaarMeasure := by
  have : (Measure.pi fun _ : Fin m => μ₁).IsAddHaarMeasure := inferInstance
  unfold matrixMeasure
  exact Measure.pi.isAddHaarMeasure _
instance : SecondCountableTopology (Matrix (Fin m) (Fin m) F) :=
  inferInstanceAs (SecondCountableTopology (Fin m → Fin m → F))
end Null
section Change
variable [MeasurableSpace F] [BorelSpace F]
def detModulusPow (g : GL (Fin m) F) : ℝ≥0 :=
  LocalField.modulus (g : Matrix (Fin m) (Fin m) F).det ^ m
end Change
end GodementJacquet
end GroundTheory.Automorphic


