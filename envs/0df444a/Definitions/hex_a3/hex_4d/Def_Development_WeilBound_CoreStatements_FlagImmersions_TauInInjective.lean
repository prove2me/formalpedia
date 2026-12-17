-- Prove2me | Definitions.hex_a3.hex_4d.Def_Development_WeilBound_CoreStatements_FlagImmersions_TauInInjective
-- name    : Development_WeilBound_CoreStatements_FlagImmersions_TauInInjective
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T02:00:00.337163+00:00
-- url     : https://prove2.me/theorems/a34d0f82-ce24-5ac6-812b-ee44bd673779
-- title:
--   Tau In Injective
-- statement:
--   Definitions and structural lemmas for Tau In Injective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/TauInInjective.lean

import Definitions.hex_6e.hex_69.Def_Development_WeilBound_CoreStatements_FlagImmersions_SpecMapFactorisation
import Definitions.hex_08.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CptFlatInputsOfPropZ
import Definitions.hex_20.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFlatHermHodgeCptConst
import Definitions.hex_f1.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PropZProvedStatement
import Definitions.hex_29.hex_01.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFreeCmTypeWeightStatement
import Definitions.hex_9f.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsSandwichOfHodgeTateFreeStatement
import Definitions.hex_2b.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointExistsUniqueEmbeddingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
namespace RootFieldNumerics.RF
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
end RootFieldNumerics.RF


