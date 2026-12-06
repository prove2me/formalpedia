-- Prove2me | Definitions.hex_8c.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaloisSmulEqValuationSubringOverDvrStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaloisSmulEqValuationSubringOverDvrStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-05T21:11:51.549975+00:00
-- url     : https://prove2.me/theorems/8c90e7ed-1f14-5aad-8b6a-7de86bb34d5c
-- title:
--   Exists Galois Smul Eq Valuation Subring Over Dvr Statement
-- statement:
--   Definitions and structural lemmas for Exists Galois Smul Eq Valuation Subring Over Dvr Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGaloisSmulEqValuationSubringOverDvrStatement.lean

import Mathlib
import Definitions.hex_fe.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaloisSmulEqValuationSubringOverDvr
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory


