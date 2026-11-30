-- Prove2me | Definitions.hex_64.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameDual
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameDual
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T09:41:23.609944+00:00
-- url     : https://prove2.me/theorems/64e5370c-00e8-426c-8cb8-2c1cc1206bff
-- title:
--   Frame Dual
-- statement:
--   Definitions and structural lemmas for Frame Dual, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameDual.lean

import Mathlib
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh GlobalTheory.FGDepth
namespace GlobalTheory.FrameDual
open Matrix Finset
variable {C : Type} [Field C]
def intSubring (v : AddValuation C (WithTop ℝ)) : Subring C where
  carrier := {x | IsIntV v x}
  zero_mem' := by simp [IsIntV]
  one_mem' := by simp [IsIntV]
  add_mem' := by
    intro x y hx hy
    exact le_trans (le_min hx hy) (v.map_add x y)
  mul_mem' := by
    intro x y hx hy
    show 0 ≤ v (x * y)
    rw [v.map_mul]; exact add_nonneg hx hy
  neg_mem' := by
    intro x hx
    show 0 ≤ v (-x)
    rw [v.map_neg]; exact hx
end GlobalTheory.FrameDual


