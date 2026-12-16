-- Prove2me | Definitions.hex_ff.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationOpenImmersion
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationOpenImmersion
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:48:30.991865+00:00
-- url     : https://prove2.me/theorems/ff03008f-9890-5268-8189-bdb472450ef9
-- title:
--   Polarization Open Immersion
-- statement:
--   Definitions and structural lemmas for Polarization Open Immersion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolarizationOpenImmersion.lean

import Mathlib
import Definitions.hex_20.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsChartOf
import Definitions.hex_13.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationBaseChangeModels
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_1a.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsChartOfOpenImmersionImageStatement
import Definitions.hex_a3.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsChartOfOpenImmersionPreimageStatement
import Definitions.hex_33.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationPullIsLineBundleStatement
import Definitions.hex_73.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationComapOpenImmersionStatement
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.Reg GlobalTheory.FlagMod
namespace GlobalTheory.PolOpen
end GlobalTheory.PolOpen


