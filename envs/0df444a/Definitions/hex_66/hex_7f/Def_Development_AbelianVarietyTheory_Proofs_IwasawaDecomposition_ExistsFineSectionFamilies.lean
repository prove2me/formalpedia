-- Prove2me | Definitions.hex_66.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFineSectionFamilies
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFineSectionFamilies
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-09T17:54:48.21341+00:00
-- url     : https://prove2.me/theorems/667f2e35-5d42-56f9-9814-d54636983b6e
-- title:
--   Exists Fine Section Families
-- statement:
--   Definitions and structural lemmas for Exists Fine Section Families, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFineSectionFamilies.lean

import Mathlib
import Definitions.hex_d1.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralCharts
import Definitions.hex_d4.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueCoeffsStableBasisStatement
import Definitions.hex_09.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StableBasisNonvanishingClosedPointStatement
import Definitions.hex_89.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultiplierPowerUnitConstantStatement
import Definitions.hex_83.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGeneratorMultiplierPowerStatement
import Definitions.hex_c4.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GeneratorCorrespondencePullbackStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.LN GlobalTheory.TorRef GlobalTheory.IntegralCombination GlobalTheory.UU Formalism.L2.Pj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.IntFam
open GlobalTheory.ZH.AdaptedSpan
end GlobalTheory.IntFam


