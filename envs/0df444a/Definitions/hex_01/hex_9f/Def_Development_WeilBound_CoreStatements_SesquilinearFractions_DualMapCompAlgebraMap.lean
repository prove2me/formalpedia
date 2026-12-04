-- Prove2me | Definitions.hex_01.hex_9f.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_DualMapCompAlgebraMap
-- name    : Development_WeilBound_CoreStatements_SesquilinearFractions_DualMapCompAlgebraMap
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T21:52:09.696018+00:00
-- url     : https://prove2.me/theorems/019f4b48-4c2b-5c8a-869c-815183eb26a1
-- title:
--   Dual Map Comp Algebra Map
-- statement:
--   Definitions and structural lemmas for Dual Map Comp Algebra Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/DualMapCompAlgebraMap.lean

import Definitions.hex_d7.hex_ec.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCMFrame
import Definitions.hex_30.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ESecCompOfIsGrpPullback
import Definitions.hex_db.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsLieNormSqBaseChange
import Definitions.hex_c5.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ExpRowsPf
import Definitions.hex_d0.hex_f1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartX
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CM GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
open scoped CategoryTheory.Obj
namespace PositivityTheory.Xgf
section Rings
variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']
end Rings
end PositivityTheory.Xgf


