-- Prove2me | Definitions.hex_6f.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlmostAllPlacesBasisIntegral
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlmostAllPlacesBasisIntegral
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T19:30:38.439165+00:00
-- url     : https://prove2.me/theorems/6fc1470c-d2cd-5257-b7c5-a0475a07d388
-- title:
--   Almost All Places Basis Integral
-- statement:
--   Definitions and structural lemmas for Almost All Places Basis Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlmostAllPlacesBasisIntegral.lean

import Mathlib
import Definitions.hex_fe.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexBoxLatticesProduct
import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_d3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntBTmulBasis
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


