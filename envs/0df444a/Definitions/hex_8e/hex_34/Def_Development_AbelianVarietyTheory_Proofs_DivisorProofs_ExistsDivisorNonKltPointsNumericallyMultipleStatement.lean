-- Prove2me | Definitions.hex_8e.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDivisorNonKltPointsNumericallyMultipleStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDivisorNonKltPointsNumericallyMultipleStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T00:42:31.905047+00:00
-- url     : https://prove2.me/theorems/8e34975a-0ab5-56ce-a4c8-caae5e470869
-- title:
--   Exists Divisor Non Klt Points Numerically Multiple Statement
-- statement:
--   Definitions and structural lemmas for Exists Divisor Non Klt Points Numerically Multiple Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDivisorNonKltPointsNumericallyMultipleStatement.lean

import Mathlib
import Definitions.hex_49.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDivisorNonKltPointsNumericallyMultiple
import Mathlib
import Definitions.hex_12.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentreAtOfIsAt
import Definitions.hex_d8.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLogMult
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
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
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.QCoh GlobalTheory.Discrepancy GlobalTheory.PairStep GlobalTheory.FieldPair


