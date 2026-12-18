-- Prove2me | Definitions.hex_5b.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationGlueHolds
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationGlueHolds
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:44:09.022827+00:00
-- url     : https://prove2.me/theorems/5b17dc0b-3980-58ae-a151-e90ab1c9fe6c
-- title:
--   Polarization Glue Holds
-- statement:
--   Definitions and structural lemmas for Polarization Glue Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolarizationGlueHolds.lean

import Mathlib
import Definitions.hex_20.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsChartOf
import Definitions.hex_a6.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialMapHoldsStatement
import Definitions.hex_dd.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationRayEventuallyStatement
import Definitions.hex_fb.hex_64.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConeConditionsCoverModelsStatement
import Definitions.hex_cd.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationOnCoverGluesStatement
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationCoverTwistedInvariantStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.TorRef
namespace GlobalTheory.TorRef
end GlobalTheory.TorRef


