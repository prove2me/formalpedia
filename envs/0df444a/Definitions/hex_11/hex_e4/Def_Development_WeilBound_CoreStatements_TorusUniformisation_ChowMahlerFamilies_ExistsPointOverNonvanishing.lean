-- Prove2me | Definitions.hex_11.hex_e4.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsPointOverNonvanishing
-- name    : Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsPointOverNonvanishing
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T09:07:23.766011+00:00
-- url     : https://prove2.me/theorems/11e4bf5c-7c93-56c7-9b95-b378248dca45
-- title:
--   Exists Point Over Nonvanishing
-- statement:
--   Definitions and structural lemmas for Exists Point Over Nonvanishing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ExistsPointOverNonvanishing.lean

import Mathlib
import Mathlib
import Definitions.hex_bf.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 GlobalTheory.CompanionTheory.Ar.Flat
namespace PositivityTheory.Xgn.PointOverExistence
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω]
end PositivityTheory.Xgn.PointOverExistence


