-- Prove2me | solution 3 for GlobalTheory.cubeLowerProj_f
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:54:17.280477+00:00
-- url     : https://prove2.me/submissions/cef27095-4d34-47d2-96d0-fa6d7a0d6a9f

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
variable {ι κ : Type} [LinearOrder ι] [LinearOrder κ] {R : Type u} [Ring R]
  {e : κ ↪o ι} {i : ι}
theorem solution (A : Cube.{v} ι R) (p : ℕ) :
    (cubeLowerProj e A).f p = ModuleCat.ofHom (Cube.termLower e A p) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
