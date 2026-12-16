-- Prove2me | Definitions.hex_34.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationOnCoverGlues
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationOnCoverGlues
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:46:26.406761+00:00
-- url     : https://prove2.me/theorems/34fa4d7a-48be-5b0c-a857-5d62f679be2f
-- title:
--   Polarization On Cover Glues
-- statement:
--   Definitions and structural lemmas for Polarization On Cover Glues, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolarizationOnCoverGlues.lean

import Mathlib
import Definitions.hex_20.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsChartOf
import Definitions.hex_59.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlueEffectiveCartierStatement
import Definitions.hex_18.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AmpleOfLocalAffineCoverStatement
import Definitions.hex_c0.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationOpenImmersionStatement
import Definitions.hex_55.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationGlueCoverStatement
import Definitions.hex_33.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationTwistedCoverStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.TorRef
namespace GlobalTheory.TorRef
end GlobalTheory.TorRef


