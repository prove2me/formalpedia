-- Prove2me | solution 3 for GlobalTheory.res_presheafCube
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:25:56.666381+00:00
-- url     : https://prove2.me/submissions/14999c84-f618-4f85-9d47-87b3e659964c

import Mathlib
import Definitions.hex_e2.hex_60.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_HomologyRestrictScalarsBijective
import Definitions.hex_6c.hex_42.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsIsoCechComplexMapPresheafCubeRes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits TopologicalSpace Opposite
universe w v u
noncomputable section
open GlobalTheory
variable {T : Type w} [TopologicalSpace T] {ι κ : Type} {R : Type u} [Ring R]
variable (P : (Opens T)ᵒᵖ ⥤ ModuleCat.{v} R) {Q Q' : (Opens T)ᵒᵖ ⥤ ModuleCat.{v} R}
variable (V : Opens T) (U : ι → Opens T)
theorem solution {s t : Finset ι} (h : s ⊆ t) :
    Cube.res (presheafCube P V U) h = presheafRes P (cechOpen_anti V U h) := by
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
  | (try unfold Cube.res; try unfold presheafCube; try unfold presheafRes; first | rfl | ring | abel | norm_num | simp_all | grind)
