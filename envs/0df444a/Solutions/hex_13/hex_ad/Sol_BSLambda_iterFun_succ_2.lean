-- Prove2me | solution 2 for BSLambda.iterFun_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:39:12.261076+00:00
-- url     : https://prove2.me/submissions/e14ebbb2-9a99-4013-8394-435c89d180d7

module
public import Definitions.hex_6b.hex_37.Def_LeanPool_BlockSpectralSensitivity_Defs_Sensitivity
public import Definitions.hex_77.hex_9a.Def_LeanPool_BlockSpectralSensitivity_Composition
set_option autoImplicit true
@[expose] public section
public section
open BSLambda
open Function
universe u
theorem solution {V : Type*} (f : Input V → Bool) (m : ℕ) :
    iterFun f (m + 1) = comp f (iterFun f m) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
