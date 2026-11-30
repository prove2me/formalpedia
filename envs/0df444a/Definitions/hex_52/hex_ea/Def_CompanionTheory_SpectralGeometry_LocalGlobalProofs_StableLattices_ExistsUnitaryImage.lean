-- Prove2me | Definitions.hex_52.hex_ea.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ExistsUnitaryImage
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ExistsUnitaryImage
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-30T14:28:13.097246+00:00
-- url     : https://prove2.me/theorems/52ea2abd-8a14-59b8-9ac2-3a156838d8e3
-- title:
--   Exists Unitary Image
-- statement:
--   Definitions and structural lemmas for Exists Unitary Image, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ExistsUnitaryImage.lean

import Mathlib
import Definitions.hex_5f.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Smooth
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_ab.hex_6e.Def_Formalism_RealPlaceAnalysis_StatementA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ChartRestriction.DS
namespace GlobalTheory.CompanionTheory.Unitarize
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {X : Type*} [AddCommGroup X] [Module ℂ X]
end GlobalTheory.CompanionTheory.Unitarize


