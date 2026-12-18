-- Prove2me | Definitions.hex_52.hex_1a.Def_Development_AutomorphicArithmetic_DivisorFrames_PlaceDegreeResidueFormula
-- name    : Development_AutomorphicArithmetic_DivisorFrames_PlaceDegreeResidueFormula
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T06:47:27.292497+00:00
-- url     : https://prove2.me/theorems/521a6c54-90c5-5f2d-be60-5d4546b1eb93
-- title:
--   Place Degree Residue Formula
-- statement:
--   Definitions and structural lemmas for Place Degree Residue Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/PlaceDegreeResidueFormula.lean

import Mathlib
import Definitions.hex_93.hex_da.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ValCount
import Definitions.hex_1f.hex_bb.Def_Development_AutomorphicArithmetic_LocalEmbeddings_VertCmp
import Definitions.hex_2c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_OrdFracEqValuationInvOfIsLocalization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing NumberField IsDedekindDomain GlobalTheory.ValCount GlobalTheory.VertCmp
open scoped Classical


