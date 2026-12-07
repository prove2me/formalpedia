-- Prove2me | solution 2 for GlobalTheory.Cube.upperFaceMap_app
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:12:50.325789+00:00
-- url     : https://prove2.me/submissions/41cd9373-ab46-43d2-8c11-0c389860f97f

import Mathlib
import Definitions.hex_59.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsIsoTermComparisonRestrictScalars
import Definitions.hex_da.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CubeComplexAcyclicIffQuasiIsoCechAug
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits HomologicalComplex
universe v u
open GlobalTheory
open GlobalTheory.Cube
variable {ι κ : Type} [LinearOrder ι] [LinearOrder κ] {R : Type u} [Ring R]
variable (e : κ ↪o ι) (i : ι)
theorem solution {A B : Cube.{v} ι R} (φ : A ⟶ B) (s : Finset κ) :
    (upperFaceMap e i φ).app s = φ.app (insert i (s.map e.toEmbedding)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
