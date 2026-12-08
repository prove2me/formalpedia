-- Prove2me | solution 3 for GroundTheory.Automorphic.GodementJacquet.leviModulusHom_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:31:34.657154+00:00
-- url     : https://prove2.me/submissions/16e9cd3f-114b-413e-8417-9efd80f75a62

import Mathlib
import Definitions.hex_27.hex_06.Def_GroundTheory_AutomorphicForms_GL2_GJFEInducedInv
import Definitions.hex_a7.hex_4a.Def_GroundTheory_AutomorphicForms_GL2_GJFEInducedChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic Measures MeasureTheory
open scoped NNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
omit [MeasurableSpace F] [BorelSpace F]
theorem solution (m : levi F n β) : leviModulusHom β m = leviModulus β m := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold leviModulusHom; try unfold leviModulus; first | rfl | simp_all | ring | omega | grind | aesop)
