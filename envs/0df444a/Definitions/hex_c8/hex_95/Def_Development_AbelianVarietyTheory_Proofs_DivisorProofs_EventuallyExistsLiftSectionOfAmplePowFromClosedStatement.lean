-- Prove2me | Definitions.hex_c8.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyExistsLiftSectionOfAmplePowFromClosedStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyExistsLiftSectionOfAmplePowFromClosedStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T00:34:57.174373+00:00
-- url     : https://prove2.me/theorems/c895ec09-adeb-5d3e-be59-bf53f33963a5
-- title:
--   Eventually Exists Lift Section Of Ample Pow From Closed Statement
-- statement:
--   Definitions and structural lemmas for Eventually Exists Lift Section Of Ample Pow From Closed Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyExistsLiftSectionOfAmplePowFromClosedStatement.lean

import Mathlib
import Definitions.hex_b8.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyExistsLiftSectionOfAmplePowFromClosed
import Definitions.hex_12.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentreAtOfIsAt
import Definitions.hex_d8.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLogMult
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.QCoh GlobalTheory.Discrepancy GlobalTheory.PairStep


