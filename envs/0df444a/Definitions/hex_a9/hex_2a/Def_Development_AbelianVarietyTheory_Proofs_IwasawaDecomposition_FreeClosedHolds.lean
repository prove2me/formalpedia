-- Prove2me | Definitions.hex_a9.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FreeClosedHolds
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FreeClosedHolds
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-09T20:45:43.604352+00:00
-- url     : https://prove2.me/theorems/a92a1546-1d4f-5d1d-a890-83256b35b3dc
-- title:
--   Free Closed Holds
-- statement:
--   Definitions and structural lemmas for Free Closed Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FreeClosedHolds.lean

import Mathlib
import Definitions.hex_3f.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SvalUpSec
import Definitions.hex_72.hex_08.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniformizationSectionExpansionStatement
import Definitions.hex_0f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFineSectionFamiliesStatement
import Definitions.hex_f6.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExpansionIndependentSectionsStatement
import Definitions.hex_c1.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExpansionConstantTermIndependentStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.LN GlobalTheory.TorRef GlobalTheory.IntegralCombination
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.TorRef
end GlobalTheory.TorRef


