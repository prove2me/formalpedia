-- Prove2me | solution 3 for GroundTheory.Global.QuasiCharacter.ofUnitary_one_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:53:48.410543+00:00
-- url     : https://prove2.me/submissions/d524e082-493f-41c1-9bea-5c04f5498b4b

import Mathlib
import Definitions.hex_fb.hex_06.Def_GroundTheory_GlobalFields_WeilGroups_QuasiCharacter
import Definitions.hex_05.hex_7c.Def_GroundTheory_GlobalFields_WeilGroups_QuasiCharacterDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GroundTheory GroundTheory.Global
noncomputable section
open GroundTheory.Global.QuasiCharacter
variable {K : Type*} [Field K] [NumberField K]
theorem solution (ψ : QuasiCharacter K) : ofUnitary 1 * ψ = ψ := by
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
  | (try unfold ofUnitary; first | rfl | ring | abel | norm_num | simp_all | grind)
