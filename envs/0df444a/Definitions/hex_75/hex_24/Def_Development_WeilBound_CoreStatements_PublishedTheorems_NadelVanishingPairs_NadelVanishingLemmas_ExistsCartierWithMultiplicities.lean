-- Prove2me | Definitions.hex_75.hex_24.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_ExistsCartierWithMultiplicities
-- name    : Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_ExistsCartierWithMultiplicities
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T02:55:00.543406+00:00
-- url     : https://prove2.me/theorems/75246148-593a-536d-871b-b4bdcd14853d
-- title:
--   Exists Cartier With Multiplicities
-- statement:
--   Definitions and structural lemmas for Exists Cartier With Multiplicities, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/NadelVanishingPairs/NadelVanishingLemmas/ExistsCartierWithMultiplicities.lean

import Mathlib
import Definitions.hex_d8.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLogMult
import Definitions.hex_13.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtCoord
import Definitions.hex_f3.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumOrdSubOneLeOrdWedgeDifferentials
import Definitions.hex_3d.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionNumberPullbackProportionalOfProporti
import Definitions.hex_4d.hex_6a.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_ExistsPrimeCartierDivisorStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.CechPic GlobalTheory.QCoh GlobalTheory.Discrepancy GlobalTheory.LogPair


