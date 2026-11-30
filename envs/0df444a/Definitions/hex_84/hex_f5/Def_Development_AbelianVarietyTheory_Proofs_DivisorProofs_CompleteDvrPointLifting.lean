-- Prove2me | Definitions.hex_84.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompleteDvrPointLifting
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompleteDvrPointLifting
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T14:59:56.586148+00:00
-- url     : https://prove2.me/theorems/84f59251-9a35-5ef5-877c-7483788928fa
-- title:
--   Complete Dvr Point Lifting
-- statement:
--   Definitions and structural lemmas for Complete Dvr Point Lifting, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompleteDvrPointLifting.lean

import Mathlib
import Definitions.hex_90.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyValExtOfOverLa
import Definitions.hex_72.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationRingPrimeDominanceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.FactorDepth
namespace GlobalTheory.FactorDepth
end GlobalTheory.FactorDepth


