-- Prove2me | Definitions.hex_e5.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogarithmBasisTransitionMatricesInverse
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogarithmBasisTransitionMatricesInverse
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T21:04:13.243144+00:00
-- url     : https://prove2.me/theorems/e53c5654-f896-5c55-9ce5-7c5b776b712a
-- title:
--   Quasi Logarithm Basis Transition Matrices Inverse
-- statement:
--   Definitions and structural lemmas for Quasi Logarithm Basis Transition Matrices Inverse, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiLogarithmBasisTransitionMatricesInverse.lean

import Mathlib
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
namespace GlobalTheory.BasisTrans
variable {B Q : Type} [CommRing B] [CommRing Q] [Algebra B Q] {σ : Type}
end GlobalTheory.BasisTrans


