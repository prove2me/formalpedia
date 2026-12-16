-- Prove2me | Definitions.hex_e3.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalResidueFieldClosedPointProjectiveComplexStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalResidueFieldClosedPointProjectiveComplexStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T20:44:18.629707+00:00
-- url     : https://prove2.me/theorems/e34d5d77-f4f5-56a7-9c46-a443746405ef
-- title:
--   Rational Residue Field Closed Point Projective Complex Statement
-- statement:
--   Definitions and structural lemmas for Rational Residue Field Closed Point Projective Complex Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalResidueFieldClosedPointProjectiveComplexStatement.lean

import Mathlib
import Definitions.hex_fb.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalResidueFieldClosedPointProjectiveComplex
import Mathlib
import Definitions.hex_12.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentreAtOfIsAt
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_16.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProjOverLocallyOfFiniteType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.QCoh GlobalTheory.Discrepancy GlobalTheory.PairStep GlobalTheory.FieldPair


