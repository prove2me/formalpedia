-- Prove2me | Definitions.hex_f3.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableLocalZeroCountStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableLocalZeroCountStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T13:36:03.362697+00:00
-- url     : https://prove2.me/theorems/f3bafc99-9326-50e9-98c4-03986290e029
-- title:
--   Measurable Local Zero Count Statement
-- statement:
--   Definitions and structural lemmas for Measurable Local Zero Count Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableLocalZeroCountStatement.lean

import Mathlib
import Definitions.hex_f9.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableLocalZeroCount
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_f1.hex_8c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsPresents_abafc9138d90d841
import Definitions.hex_34.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JoinCol
import Definitions.hex_19.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableZeroCountStatement
import Definitions.hex_c8.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RandomSectionZeroCountStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.Published.ArDegreeModel GlobalTheory.CompanionTheory.FSCrofton
open scoped ENNReal


