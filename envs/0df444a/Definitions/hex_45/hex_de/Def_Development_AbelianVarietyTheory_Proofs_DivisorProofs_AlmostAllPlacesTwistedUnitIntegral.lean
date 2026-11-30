-- Prove2me | Definitions.hex_45.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlmostAllPlacesTwistedUnitIntegral
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlmostAllPlacesTwistedUnitIntegral
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T19:47:19.30614+00:00
-- url     : https://prove2.me/theorems/45de07db-c8a6-56dc-9add-3ce23d39f168
-- title:
--   Almost All Places Twisted Unit Integral
-- statement:
--   Definitions and structural lemmas for Almost All Places Twisted Unit Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlmostAllPlacesTwistedUnitIntegral.lean

import Mathlib
import Definitions.hex_92.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugatedTensorIntegrality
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


