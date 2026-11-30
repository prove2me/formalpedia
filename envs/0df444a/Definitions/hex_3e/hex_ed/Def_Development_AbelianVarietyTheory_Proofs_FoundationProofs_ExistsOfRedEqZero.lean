-- Prove2me | Definitions.hex_3e.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsOfRedEqZero
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsOfRedEqZero
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T11:28:29.425502+00:00
-- url     : https://prove2.me/theorems/3eed6402-11d9-4462-b969-00b8ca8cbba6
-- title:
--   Exists Of Red Eq Zero
-- statement:
--   Definitions and structural lemmas for Exists Of Red Eq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsOfRedEqZero.lean

import Mathlib
import Definitions.hex_c2.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CyclotomicDvdExpandOfCoprime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Col PowerSeries
noncomputable section
namespace GlobalTheory.Col.NormFrob
end GlobalTheory.Col.NormFrob
namespace GlobalTheory.Col.NormFrob
variable {R : Type} [CommRing R] (p : ℕ) [hp : Fact p.Prime]
abbrev red : PowerSeries R →+* PowerSeries (R ⧸ Ideal.span {(p : R)}) :=
  PowerSeries.map (Ideal.Quotient.mk (Ideal.span {(p : R)}))
end GlobalTheory.Col.NormFrob
namespace GlobalTheory.Col.NormFrob
variable {R : Type} [CommRing R] (p : ℕ) [hp : Fact p.Prime]
end GlobalTheory.Col.NormFrob


