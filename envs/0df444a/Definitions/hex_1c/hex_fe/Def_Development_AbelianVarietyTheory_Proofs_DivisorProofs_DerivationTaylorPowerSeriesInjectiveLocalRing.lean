-- Prove2me | Definitions.hex_1c.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationTaylorPowerSeriesInjectiveLocalRing
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationTaylorPowerSeriesInjectiveLocalRing
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T21:24:25.072134+00:00
-- url     : https://prove2.me/theorems/1cfe5d25-8d03-5935-88a5-1d3b9c288e89
-- title:
--   Derivation Taylor Power Series Injective Local Ring
-- statement:
--   Definitions and structural lemmas for Derivation Taylor Power Series Injective Local Ring, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivationTaylorPowerSeriesInjectiveLocalRing.lean

import Mathlib
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDerApply
import Definitions.hex_b8.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TaylorIsRingHomStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.FormalOrigin MvPowerSeries
noncomputable section
namespace GlobalTheory.TaylorInj
section Rel
variable {σ S : Type} [CommRing S]
def Rel (e : ℕ) (F G : MvPowerSeries σ S) : Prop :=
  (e : ℕ∞) ≤ G.order ∧ ((e + 1 : ℕ) : ℕ∞) ≤ (F - G).order
end Rel
end GlobalTheory.TaylorInj
namespace GlobalTheory.TaylorInj
section Main
variable {R A : Type} [CommRing R] [Algebra ℚ R] [CommRing A] {n : ℕ}
end Main
end GlobalTheory.TaylorInj


