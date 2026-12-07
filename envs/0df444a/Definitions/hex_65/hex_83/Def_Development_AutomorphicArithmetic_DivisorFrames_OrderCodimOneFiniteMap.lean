-- Prove2me | Definitions.hex_65.hex_83.Def_Development_AutomorphicArithmetic_DivisorFrames_OrderCodimOneFiniteMap
-- name    : Development_AutomorphicArithmetic_DivisorFrames_OrderCodimOneFiniteMap
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-07T18:41:38.047665+00:00
-- url     : https://prove2.me/theorems/6583c9bf-5081-5b37-8d09-bb6a1853c437
-- title:
--   Order Codim One Finite Map
-- statement:
--   Definitions and structural lemmas for Order Codim One Finite Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/OrderCodimOneFiniteMap.lean

import Mathlib
import Definitions.hex_93.hex_da.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ValCount
import Definitions.hex_55.hex_71.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsValuationSubringDominatingSubring
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_2e.hex_b7.Def_Development_AutomorphicArithmetic_DivisorFrames_ValuationRingOfFiniteDominating
import Definitions.hex_cf.hex_77.Def_Development_AutomorphicArithmetic_DivisorFrames_OrderEqValuationCodimOne
import Definitions.hex_90.hex_96.Def_Development_AutomorphicArithmetic_DivisorFrames_ResidueDegreeEqValuationDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry IsLocalRing GlobalTheory GlobalTheory.ValCount GlobalTheory.TrueGeo
open scoped Classical


