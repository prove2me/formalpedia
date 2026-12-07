-- Prove2me | solution 2 for UpperTheory.V.AlgebraTools.Cx.Hom.coe_Z
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:01:44.804588+00:00
-- url     : https://prove2.me/submissions/a4722d3f-4cd0-4ccc-8c5b-2d722e2c839c

import Mathlib
import Definitions.hex_b9.hex_f5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ContinuousContractNth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.AlgebraTools
attribute [instance] Cx.grp Cx.mod
open UpperTheory.V.AlgebraTools.Cx
variable {A : Type} [CommRing A]
open UpperTheory.V.AlgebraTools.Cx.Hom
variable {K L N : Cx A}
theorem solution (φ : Hom K L) {n : ℕ} (z : K.Z n) : (φ.Z n z).1 = φ.f n z.1 := by 
  rfl
