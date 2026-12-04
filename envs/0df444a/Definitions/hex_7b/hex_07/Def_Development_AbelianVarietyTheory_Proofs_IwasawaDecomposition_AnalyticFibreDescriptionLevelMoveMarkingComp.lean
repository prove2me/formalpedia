-- Prove2me | Definitions.hex_7b.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AnalyticFibreDescriptionLevelMoveMarkingComp
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AnalyticFibreDescriptionLevelMoveMarkingComp
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T18:50:47.27053+00:00
-- url     : https://prove2.me/theorems/7b07fc10-babd-5900-ae33-643ae4ae8208
-- title:
--   Analytic Fibre Description Level Move Marking Comp
-- statement:
--   Definitions and structural lemmas for Analytic Fibre Description Level Move Marking Comp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AnalyticFibreDescriptionLevelMoveMarkingComp.lean

import Mathlib
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_41.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibExtMarked
import Definitions.hex_8e.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AnFibLift
import Definitions.hex_a1.hex_44.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrMoveValues
import Definitions.hex_a5.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_HolPairA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict GlobalTheory.Dict.Lift
namespace GlobalTheory.Dict.FibreMove
end GlobalTheory.Dict.FibreMove


