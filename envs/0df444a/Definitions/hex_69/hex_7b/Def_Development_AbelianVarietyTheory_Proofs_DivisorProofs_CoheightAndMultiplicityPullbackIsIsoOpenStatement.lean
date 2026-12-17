-- Prove2me | Definitions.hex_69.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoheightAndMultiplicityPullbackIsIsoOpenStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoheightAndMultiplicityPullbackIsIsoOpenStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T00:46:39.213807+00:00
-- url     : https://prove2.me/theorems/697b9388-9dd0-5a86-a78e-8c07af57d745
-- title:
--   Coheight And Multiplicity Pullback Is Iso Open Statement
-- statement:
--   Definitions and structural lemmas for Coheight And Multiplicity Pullback Is Iso Open Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoheightAndMultiplicityPullbackIsIsoOpenStatement.lean

import Mathlib
import Definitions.hex_1e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoheightAndMultiplicityPullbackIsIsoOpen
import Definitions.hex_d8.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLogMult
import Definitions.hex_13.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtCoord
import Definitions.hex_f3.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumOrdSubOneLeOrdWedgeDifferentials
import Definitions.hex_3d.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionNumberPullbackProportionalOfProporti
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


