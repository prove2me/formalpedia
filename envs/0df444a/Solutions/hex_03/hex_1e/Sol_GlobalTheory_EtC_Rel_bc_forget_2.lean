-- Prove2me | solution 2 for GlobalTheory.EtC.Rel.bc_forget
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:18:09.513856+00:00
-- url     : https://prove2.me/submissions/87e9e9cb-1195-4d30-8487-f195ec46f2c1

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
