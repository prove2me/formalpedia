-- Prove2me | Definitions.hex_de.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGoodBase
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGoodBase
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T14:02:18.848287+00:00
-- url     : https://prove2.me/theorems/dea916c7-4c95-550a-b76d-bd24b18cf189
-- title:
--   Exists Good Base
-- statement:
--   Definitions and structural lemmas for Exists Good Base, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsGoodBase.lean

import Mathlib
import Definitions.hex_2d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLieBase
import Definitions.hex_d1.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBaseOfFlagCpt
import Definitions.hex_7a.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricLieFramesSmoothHermitianOffBoundary
import Definitions.hex_0f.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricLieGramIsGoodMumfordStatement
import Definitions.hex_fb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricChernIntegralEqCovolumeMulFlagDegreeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.LieBase
open Classical


