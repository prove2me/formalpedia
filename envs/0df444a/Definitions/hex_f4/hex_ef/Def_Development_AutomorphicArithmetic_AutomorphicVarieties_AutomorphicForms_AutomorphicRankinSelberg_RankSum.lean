-- Prove2me | Definitions.hex_f4.hex_ef.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AutomorphicRankinSelberg_RankSum
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AutomorphicRankinSelberg_RankSum
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T15:22:06.383232+00:00
-- url     : https://prove2.me/theorems/f4ef50d9-5d69-5869-9073-fb69f4fa3ff4
-- title:
--   Rank Sum
-- statement:
--   Definitions and structural lemmas for Rank Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/AutomorphicRankinSelberg/RankSum.lean

import Definitions.hex_76.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AutomorphicRankinSelberg_StripInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set CongruenceSubgroup UpperTheory.V.Af UpperTheory.V.Sd
open UpperHalfPlane hiding I
open scoped MatrixGroups ModularForm ComplexConjugate


