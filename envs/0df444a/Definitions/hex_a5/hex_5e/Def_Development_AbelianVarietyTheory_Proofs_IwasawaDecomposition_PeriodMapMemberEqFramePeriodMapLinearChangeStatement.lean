-- Prove2me | Definitions.hex_a5.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodMapMemberEqFramePeriodMapLinearChangeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodMapMemberEqFramePeriodMapLinearChangeStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T01:26:02.910338+00:00
-- url     : https://prove2.me/theorems/a55ea7ff-b939-5837-ad0b-a20408a4f4d7
-- title:
--   Period Map Member Eq Frame Period Map Linear Change Statement
-- statement:
--   Definitions and structural lemmas for Period Map Member Eq Frame Period Map Linear Change Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PeriodMapMemberEqFramePeriodMapLinearChangeStatement.lean

import Mathlib
import Definitions.hex_64.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodMapMemberEqFramePeriodMapLinearChange
import Mathlib
import Definitions.hex_e0.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultOfNotMem
import Definitions.hex_7f.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricUniformisationSmoothOnInterior
import Definitions.hex_d7.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PtEqOfPtOfFrameEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.LieBase
open Classical
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame
open GlobalTheory.PointChern Filter Topology
open scoped Matrix


