-- Prove2me | Definitions.hex_d3.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralOfArcsAndGoodReductionPoints
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralOfArcsAndGoodReductionPoints
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T05:51:59.238231+00:00
-- url     : https://prove2.me/theorems/d3389826-024d-5513-9960-750adb3292a1
-- title:
--   Integral Of Arcs And Good Reduction Points
-- statement:
--   Definitions and structural lemmas for Integral Of Arcs And Good Reduction Points, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralOfArcsAndGoodReductionPoints.lean

import Mathlib
import Definitions.hex_ab.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalisedModelUniformisationBaseChange
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_26.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpMapClosedPointOfSurjective
import Definitions.hex_b3.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowerSeriesOfNoPoleAwayUniformizerXStatement
import Definitions.hex_cd.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDiscreteValuationRingLocalizationPowerSeriesUnStatement
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_27.hex_3e.Thm_GlobalTheory_FlagMod_le_preimage_comp
import Theorems.hex_db.hex_bd.Thm_GlobalTheory_Toroidal_IsMonomial_tau
import Theorems.hex_31.hex_97.Thm_GlobalTheory_UnifDifferential_le_preimage_comp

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
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke.FibreFramesOnModels
open GlobalTheory.KeyUnitModels
open GlobalTheory.LocM (KeyAt)
open GlobalTheory.FlagMod (GChart ev tau tau_le le_preimage_comp)
open scoped LaurentSeries
open GlobalTheory.ArcIntegral
namespace GlobalTheory.ArcIntegralMixed
end GlobalTheory.ArcIntegralMixed


