-- Prove2me | Definitions.hex_92.hex_22.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_EventuallyFactorThroughTowerIffLimit
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_EventuallyFactorThroughTowerIffLimit
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T11:24:38.083682+00:00
-- url     : https://prove2.me/theorems/9222804d-2dfb-4b22-a249-228be8166259
-- title:
--   Eventually Factor Through Tower Iff Limit
-- statement:
--   Definitions and structural lemmas for Eventually Factor Through Tower Iff Limit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/SeparableMatrixStability/EventuallyFactorThroughTowerIffLimit.lean

import Definitions.hex_4f.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_MapEta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix Filter UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools UpperTheory.V.Pa
def stabR {P Z : Type} [Group P] (c : P → Z) : Subgroup P where
  carrier := {k | ∀ g, c (g * k) = c g}
  one_mem' g := by rw [mul_one]
  mul_mem' {a b} ha hb g := by rw [← mul_assoc, hb, ha]
  inv_mem' {a} ha g := by
    have := ha (g * a⁻¹)
    rw [inv_mul_cancel_right] at this
    exact this.symm


