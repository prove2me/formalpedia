-- Prove2me | Definitions.hex_08.hex_f8.Def_Development_WeilBound_CoreStatements_CentralCharts_PotLoc
-- name    : Development_WeilBound_CoreStatements_CentralCharts_PotLoc
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T17:29:58.485486+00:00
-- url     : https://prove2.me/theorems/08f8d737-5a39-5cd9-9661-ef4c5adb4732
-- title:
--   Pot Loc
-- statement:
--   Definitions and structural lemmas for Pot Loc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/PotLoc.lean

import Definitions.hex_df.hex_19.Def_Development_WeilBound_CoreStatements_FlagImmersions_ContAtOfHoloOn
import Definitions.hex_0f.hex_9b.Def_Development_WeilBound_CoreStatements_FlagImmersions_CoordsOrbit
import Definitions.hex_0a.hex_0b.Def_Development_WeilBound_CoreStatements_FlagImmersions_IsHolToOfLocal
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace AnalyticReference
open AlgebraicGeometry CategoryTheory NumberField Filter Topology Matrix
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.PB RootFieldNumerics
open scoped ComplexOrder
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Tor.Level H} {Xo : Moduli D l}
  {c : Coeff l} {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)}
end AnalyticReference


