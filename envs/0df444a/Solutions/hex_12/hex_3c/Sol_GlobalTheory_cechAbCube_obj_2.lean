-- Prove2me | solution 2 for GlobalTheory.cechAbCube_obj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:49:46.515076+00:00
-- url     : https://prove2.me/submissions/360a7b5c-c261-442f-b30c-8f62de6f027a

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
variable {T : Type w} [TopologicalSpace T] {ι : Type}
  (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{v}) {Q Q' : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{v}}
  (V : Opens T) (U : ι → Opens T)
theorem solution (s : Finset ι) :
    (cechAbCube P V U).obj s = ModuleCat.of ℤ (P.obj (op (cechOpen V U s))) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
