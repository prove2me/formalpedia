-- Prove2me | solution 2 for UpperTheory.V.KT.Cell.smul_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:14:03.090677+00:00
-- url     : https://prove2.me/submissions/51638f36-ead8-49de-9862-5c97a844df03

import Mathlib
import Definitions.hex_31.hex_aa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_SmulStrictMono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.KT
variable (L : Type) [Field L] [NumberField L] (N : ℕ)
variable {L N}
variable (L N)
variable {L N}
variable (L N)
variable {L N}
theorem solution (g : Gm L N) (F : Cell L N) : (g • F).1 = (fun h => g • h) '' F.1 := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | simp_all
