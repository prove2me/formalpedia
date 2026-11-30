-- Prove2me | Definitions.hex_bb.hex_64.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IntegralOverPlaceDensity
-- name    : Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IntegralOverPlaceDensity
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T09:21:32.745259+00:00
-- url     : https://prove2.me/theorems/bb64d743-a0af-51ee-aa8b-24975f0899b5
-- title:
--   Integral Over Place Density
-- statement:
--   Definitions and structural lemmas for Integral Over Place Density, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/IntegralOverPlaceDensity.lean

import Mathlib
import Mathlib
import Definitions.hex_bf.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_42.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointExistsUniqueEmbedding
import Definitions.hex_4d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFib
import Definitions.hex_1f.hex_5e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDerived
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 GlobalTheory.CompanionTheory.Ar.Flat
namespace PositivityTheory.Xgn.PlaceIntegralDensity
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
end PositivityTheory.Xgn.PlaceIntegralDensity


