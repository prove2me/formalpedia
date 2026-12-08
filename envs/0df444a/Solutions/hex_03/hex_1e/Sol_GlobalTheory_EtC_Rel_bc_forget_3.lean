-- Prove2me | solution 3 for GlobalTheory.EtC.Rel.bc_forget
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:10:39.902996+00:00
-- url     : https://prove2.me/submissions/47d2473d-cf39-4992-8991-c1f7506d5e64

import Mathlib
import Definitions.hex_c7.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalMapMul
import Definitions.hex_c4.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsContinuousForgetForget
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.Rel
variable (X : Scheme.{0})
variable {X} {Y : Scheme.{0}} (f : Y ⟶ X)
set_option backward.isDefEq.respectTransparency.types false
theorem solution : bc f ⋙ Scheme.Etale.forget Y = Scheme.Etale.forget X ⋙ Over.pullback f := by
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
  | (try unfold Scheme.Etale.forget; try unfold Over.pullback; first | rfl | ring | abel | norm_num | simp_all | grind)
