-- Prove2me | Definitions.hex_d0.hex_86.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeOperatorAlternatingSeriesIdentity
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeOperatorAlternatingSeriesIdentity
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T15:05:28.669055+00:00
-- url     : https://prove2.me/theorems/d086256b-fee7-4dc4-a97f-ce9a072449fa
-- title:
--   Hecke Operator Alternating Series Identity
-- statement:
--   Definitions and structural lemmas for Hecke Operator Alternating Series Identity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeckeOperatorAlternatingSeriesIdentity.lean

import Mathlib
import Definitions.hex_b0.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FiniteResidueFieldPadicInt
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SumAlternatingCardElementarySublatticesAboveStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LatHecke
namespace GlobalTheory.HeckeSeries
open Classical
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Finite (IsLocalRing.ResidueField O)] [Field K] [Algebra O K] [IsFractionRing O K] {r : ℕ}
end GlobalTheory.HeckeSeries


