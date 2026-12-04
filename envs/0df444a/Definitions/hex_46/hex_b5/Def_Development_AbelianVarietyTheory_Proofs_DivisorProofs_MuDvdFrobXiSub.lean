-- Prove2me | Definitions.hex_46.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MuDvdFrobXiSub
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MuDvdFrobXiSub
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T21:09:16.52957+00:00
-- url     : https://prove2.me/theorems/46b58e5e-7603-5bf5-90eb-de8bb110b6f8
-- title:
--   Mu Dvd Frob Xi Sub
-- statement:
--   Definitions and structural lemmas for Mu Dvd Frob Xi Sub, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MuDvdFrobXiSub.lean

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_fc.hex_39.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMixedTsub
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
open GlobalTheory.QLog GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta
namespace GlobalTheory.WinLift
section Nil
end Nil
end GlobalTheory.WinLift
namespace GlobalTheory.WinLift
section Frob
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
end Frob
end GlobalTheory.WinLift
namespace GlobalTheory.WinLift
section Frame
variable {p : ℕ} [Fact p.Prime] {C : Type} [Field C] [IsAlgClosed C] [CharZero C]
  {v : Valuation C NNReal} {O : Type} [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O] {ε : PreTilt O p}
variable (F : BFrame ε)
end Frame
end GlobalTheory.WinLift


