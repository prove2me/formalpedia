-- Prove2me | Definitions.hex_ba.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemidirectCosetPairingEqZeroOrTwist
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemidirectCosetPairingEqZeroOrTwist
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T12:15:36.128799+00:00
-- url     : https://prove2.me/theorems/ba0610f3-19b0-421e-a431-dfd99811c342
-- title:
--   Semidirect Coset Pairing Eq Zero Or Twist
-- statement:
--   Definitions and structural lemmas for Semidirect Coset Pairing Eq Zero Or Twist, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemidirectCosetPairingEqZeroOrTwist.lean

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_59.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierSumsCosetsSemidirectCyclic
import Definitions.hex_b1.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_FiniteGroupFunctionPairingEqZeroOfDistinctIrredu
import Definitions.hex_ed.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_StarVirtualCharacterEqApplyInv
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
namespace GlobalTheory.CliffTwo
def twistRep {H V : Type} [Group H] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ H V)
    (ν : H →* ℂˣ) : Representation ℂ H V where
  toFun x := ((ν x : ℂˣ) : ℂ) • ρ x
  map_one' := by simp
  map_mul' x y := by rw [map_mul, map_mul, Units.val_mul, smul_mul_smul_comm]
end GlobalTheory.CliffTwo


