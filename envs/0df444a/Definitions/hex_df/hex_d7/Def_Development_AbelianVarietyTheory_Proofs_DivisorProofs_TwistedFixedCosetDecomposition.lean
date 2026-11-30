-- Prove2me | Definitions.hex_df.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedFixedCosetDecomposition
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedFixedCosetDecomposition
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T12:08:09.855109+00:00
-- url     : https://prove2.me/theorems/dfd7c555-72a6-4a61-88e6-8d87032aaeb3
-- title:
--   Twisted Fixed Coset Decomposition
-- statement:
--   Definitions and structural lemmas for Twisted Fixed Coset Decomposition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedFixedCosetDecomposition.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.TwLangAb
def fixedSubgroup {M : Type*} [Group M] (τ : M →* M) : Subgroup M where
  carrier := {x | τ x = x}
  one_mem' := map_one τ
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    rw [map_mul, ha, hb]
  inv_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq] at ha ⊢
    rw [map_inv, ha]
end GlobalTheory.TwLangAb


