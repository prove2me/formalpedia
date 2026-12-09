-- Prove2me | Definitions.hex_f9.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniformizationSectionExpansion
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniformizationSectionExpansion
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-09T00:11:31.599863+00:00
-- url     : https://prove2.me/theorems/f94aac18-fde5-5feb-8335-6465105bec42
-- title:
--   Uniformization Section Expansion
-- statement:
--   Definitions and structural lemmas for Uniformization Section Expansion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UniformizationSectionExpansion.lean

import Mathlib
import Definitions.hex_3f.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SvalUpSec
import Definitions.hex_a2.hex_49.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsDivOfExpandsAt
import Definitions.hex_9b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_CstDvdOfCstMulEqZero
import Definitions.hex_fc.hex_3d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_NuExtA
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DivisibilityOnClosedFibreSpreadsStatement
import Definitions.hex_57.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExpansionScaledSectionCoordinatesStatement
import Definitions.hex_48.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExpansionScaledSectionDivisibilityStatement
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
namespace GlobalTheory.IntegralLift
end GlobalTheory.IntegralLift


