-- Prove2me | Definitions.hex_17.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumSemidirectCosetCharacterOrthZero
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumSemidirectCosetCharacterOrthZero
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T12:16:20.553484+00:00
-- url     : https://prove2.me/theorems/17a32f93-e6ae-43e0-8518-30fe8b865893
-- title:
--   Finsum Semidirect Coset Character Orth Zero
-- statement:
--   Definitions and structural lemmas for Finsum Semidirect Coset Character Orth Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinsumSemidirectCosetCharacterOrthZero.lean

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_59.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierSumsCosetsSemidirectCyclic
import Definitions.hex_0c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CentralIdempotentIrreducibleCharacterProps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
namespace GlobalTheory.Shin.CosetOrth
def twist {H V : Type} [Group H] [AddCommGroup V] [Module ℂ V] (η : H →* ℂˣ) (a : ℕ)
    (ρ : Representation ℂ H V) : Representation ℂ H V where
  toFun x := ((η x : ℂ) ^ a) • ρ x
  map_one' := by simp
  map_mul' x y := by
    rw [map_mul, map_mul, Units.val_mul, mul_pow, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, mul_comm]
end GlobalTheory.Shin.CosetOrth


