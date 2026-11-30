-- Prove2me | Definitions.hex_08.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompletedLaurentQuotPrimeEquivLaurentFp
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompletedLaurentQuotPrimeEquivLaurentFp
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T11:36:58.032205+00:00
-- url     : https://prove2.me/theorems/08494d61-cc3b-5ea4-9c72-89d77a3c9e24
-- title:
--   Exists Completed Laurent Quot Prime Equiv Laurent Fp
-- statement:
--   Definitions and structural lemmas for Exists Completed Laurent Quot Prime Equiv Laurent Fp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsCompletedLaurentQuotPrimeEquivLaurentFp.lean

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5
namespace GlobalTheory.K5
noncomputable def lauRed (p : ℕ) [Fact p.Prime] : Lau p →+* LaurentSeries (ZMod p) where
  toFun x := HahnSeries.map x (PadicInt.toZMod (p := p))
  map_one' := HahnSeries.map_one (PadicInt.toZMod (p := p)).toMonoidWithZeroHom
  map_mul' x y := HahnSeries.map_mul (PadicInt.toZMod (p := p)).toNonUnitalRingHom
  map_zero' := by ext n; simp
  map_add' x y := by ext n; simp
end GlobalTheory.K5


