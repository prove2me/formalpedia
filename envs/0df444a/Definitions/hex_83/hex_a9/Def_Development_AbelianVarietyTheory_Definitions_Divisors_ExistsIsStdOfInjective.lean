-- Prove2me | Definitions.hex_83.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsStdOfInjective
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsStdOfInjective
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T11:01:11.172044+00:00
-- url     : https://prove2.me/theorems/83a99a5a-90e0-5e2a-9cd4-4e913ff045b1
-- title:
--   Exists Is Std Of Injective
-- statement:
--   Definitions and structural lemmas for Exists Is Std Of Injective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsIsStdOfInjective.lean

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers TensorProduct
namespace GlobalTheory.PDA.Model
variable {B : Type} [CommRing B] {J : Ideal B}
def gam (n : ℕ) (x : ZMod 4) : ZMod 4 :=
  if x = 0 ∨ x = 2 then (if n = 0 then 1 else if n = 1 ∨ n = 4 then x else 0) else 0
end GlobalTheory.PDA.Model


