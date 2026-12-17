-- Prove2me | Definitions.hex_4a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasChernIntegralPointPolyCovol
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasChernIntegralPointPolyCovol
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T12:38:53.60761+00:00
-- url     : https://prove2.me/theorems/4ab7c03f-941d-5d29-972d-8e304b7366ba
-- title:
--   Has Chern Integral Point Poly Covol
-- statement:
--   Definitions and structural lemmas for Has Chern Integral Point Poly Covol, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasChernIntegralPointPolyCovol.lean

import Mathlib
import Definitions.hex_fe.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointPoly
import Definitions.hex_cb.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernTopFormNegativePartEqZeroOfNonnegOnOpenStatement
import Definitions.hex_28.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernTopPointClassHodgeMetricLieNonnegStatement
import Definitions.hex_93.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricPointClassFormMassEqCovolumeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.LieBase
open Classical
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame
namespace GlobalTheory.LieBase
end GlobalTheory.LieBase


