-- Prove2me | Definitions.hex_dd.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixedUnitEqNormAlmostAllPlaces
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixedUnitEqNormAlmostAllPlaces
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T20:53:10.250701+00:00
-- url     : https://prove2.me/theorems/dd31dca9-f779-5610-9280-0c0d7557fe53
-- title:
--   Fixed Unit Eq Norm Almost All Places
-- statement:
--   Definitions and structural lemmas for Fixed Unit Eq Norm Almost All Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FixedUnitEqNormAlmostAllPlaces.lean

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_d3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntBTmulBasis
import Definitions.hex_72.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmallB
import Definitions.hex_c0.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyAdicIntegralSpanClosedMulStar
import Definitions.hex_e9.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdicIntegralTensorBasisHenselExistsUniqueSqrtStatement
import Definitions.hex_3e.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTwistedNormModMaxIdealAdicTensorStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount IsDedekindDomain GlobalTheory.AdicSpan
open scoped TensorProduct Classical
noncomputable section
namespace GlobalTheory.LocNorm
end GlobalTheory.LocNorm


