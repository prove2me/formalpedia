-- Prove2me | solution 3 for GlobalTheory.UnitaryStd.act_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:36:34.545501+00:00
-- url     : https://prove2.me/submissions/5f780b9e-39a8-4208-89e8-597ead01a340

import Mathlib
import Definitions.hex_75.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BasisApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open GlobalTheory GlobalTheory.UnitaryStd
variable {r g : ℕ}
variable {E : Type} [Field E] [NumberField E] (ρ : 𝓞 E →+* Matrix (Fin r) (Fin r) ℤ) (g : ℕ)
variable {ρ g}
variable (ρ g)
theorem solution (a : 𝓞 E) (x : Lat ρ g) : act ρ g a x = a • x := by 
  rfl
