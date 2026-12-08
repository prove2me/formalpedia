-- Prove2me | solution 3 for GlobalTheory.Cube.upperFaceMap_app
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:53:53.466123+00:00
-- url     : https://prove2.me/submissions/4d2573ab-44e7-43f2-97a2-9f1e1255a29e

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold upperFaceMap; try unfold app; try unfold insert; first | rfl | ring | abel | norm_num | simp_all | grind)
