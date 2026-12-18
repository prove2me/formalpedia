-- Prove2me | Definitions.hex_76.hex_38.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ChineseRemainderFiniteCover
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ChineseRemainderFiniteCover
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T01:55:20.076266+00:00
-- url     : https://prove2.me/theorems/76389198-11a0-57b4-b55e-6561b74b88c3
-- title:
--   Chinese Remainder Finite Cover
-- statement:
--   Definitions and structural lemmas for Chinese Remainder Finite Cover, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/ChineseRemainderFiniteCover.lean

import Mathlib
import Definitions.hex_11.hex_e0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ResidueOfTraceIsFiberSum
import Definitions.hex_4b.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCoverChartSmoothNormal
import Definitions.hex_28.hex_54.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsOfLi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KaehlerDifferential GlobalTheory.CechDR GlobalTheory.PD GlobalTheory.WH GlobalTheory.W1 UpperTheory.Gal.productCup_of_system
open scoped TensorProduct


