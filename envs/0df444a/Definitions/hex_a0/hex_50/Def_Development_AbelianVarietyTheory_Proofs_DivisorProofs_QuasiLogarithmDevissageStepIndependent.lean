-- Prove2me | Definitions.hex_a0.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogarithmDevissageStepIndependent
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogarithmDevissageStepIndependent
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T21:04:07.504933+00:00
-- url     : https://prove2.me/theorems/a050f2f5-a63f-538a-b7d1-0b915c9ff33a
-- title:
--   Quasi Logarithm Devissage Step Independent
-- statement:
--   Definitions and structural lemmas for Quasi Logarithm Devissage Step Independent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiLogarithmDevissageStepIndependent.lean

import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map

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
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
namespace GlobalTheory.DevStep
def coeffIdeal {B Q : Type} [CommRing B] [CommRing Q] [Algebra B Q] (N : Ideal B) : Submodule B Q :=
  Submodule.map (Algebra.linearMap B Q) N
end GlobalTheory.DevStep


