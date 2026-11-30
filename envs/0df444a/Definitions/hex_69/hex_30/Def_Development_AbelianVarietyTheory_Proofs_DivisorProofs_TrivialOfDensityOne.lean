-- Prove2me | Definitions.hex_69.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivialOfDensityOne
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivialOfDensityOne
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T13:25:43.04398+00:00
-- url     : https://prove2.me/theorems/69307a44-2df7-59a6-bda7-2d45dd2bb3fc
-- title:
--   Trivial Of Density One
-- statement:
--   Definitions and structural lemmas for Trivial Of Density One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TrivialOfDensityOne.lean

import Mathlib
import Definitions.hex_a0.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TrivialOfDensityOne
import Definitions.hex_1b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeLEntireAndNonzeroAtOneHolds
import Definitions.hex_39.hex_01.Def_GroundTheory_GlobalFields_TateThesis_PrimeZetaPole
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.L2.Host (HChar)
noncomputable section
namespace GlobalTheory.DensityOneTriv
variable {L : Type} [Field L] [NumberField L]
def xP (s : ℝ) (P : HeightOneSpectrum (𝓞 L)) : ℝ := (Ideal.absNorm P.asIdeal : ℝ) ^ (-s)
end GlobalTheory.DensityOneTriv


