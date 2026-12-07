-- Prove2me | solution 2 for UpperTheory.V.KT.Simp.smul_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:14:04.245357+00:00
-- url     : https://prove2.me/submissions/827a6c35-f2db-41ce-944a-1626f56c95f5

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
variable (L N)
variable {L N}
theorem solution {p : ℕ} (g : Gm L N) (s : Simp L N p) (i : Fin (p + 1)) :
    (g • s).1 i = g • s.1 i := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | simp_all
