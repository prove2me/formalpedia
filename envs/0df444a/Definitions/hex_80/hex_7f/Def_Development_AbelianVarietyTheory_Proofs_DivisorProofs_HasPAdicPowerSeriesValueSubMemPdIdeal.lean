-- Prove2me | Definitions.hex_80.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasPAdicPowerSeriesValueSubMemPdIdeal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasPAdicPowerSeriesValueSubMemPdIdeal
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T21:17:13.530584+00:00
-- url     : https://prove2.me/theorems/807f409d-7a42-5434-bd9b-bb0d84b7ff4c
-- title:
--   Has PAdic Power Series Value Sub Mem Pd Ideal
-- statement:
--   Definitions and structural lemmas for Has PAdic Power Series Value Sub Mem Pd Ideal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasPAdicPowerSeriesValueSubMemPdIdeal.lean

import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
namespace GlobalTheory.HasValCong
open scoped Nat
section Ring
variable {B : Type} [CommRing B]
end Ring
section Monomial
variable {B : Type} [CommRing B] {σ : Type}
variable [Fintype σ] {Q : Type} [CommRing Q] [Algebra B Q]
end Monomial
end GlobalTheory.HasValCong


