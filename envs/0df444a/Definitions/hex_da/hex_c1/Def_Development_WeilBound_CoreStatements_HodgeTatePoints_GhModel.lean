-- Prove2me | Definitions.hex_da.hex_c1.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GhModel
-- name    : Development_WeilBound_CoreStatements_HodgeTatePoints_GhModel
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T10:15:40.964987+00:00
-- url     : https://prove2.me/theorems/dac13efa-6993-5fd9-b6ea-01020dff4841
-- title:
--   Gh Model
-- statement:
--   Definitions and structural lemmas for Gh Model, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/GhModel.lean

import Mathlib
import Definitions.hex_cb.hex_ef.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GhModelAlg
import Definitions.hex_27.hex_31.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GhModelGeo
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_17.hex_75.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_HodgeTateNormComparison
import Definitions.hex_11.hex_fb.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Birational
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField MvPolynomial GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
set_option backward.isDefEq.respectTransparency false
namespace PositivityTheory.HtPt.Gh
open GlobalTheory.CompanionTheory.Ar.LieTangent
section Reg
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {S : Finset ℕ}
  {Ω : Type} [Field Ω] {K : Type} [Fintype K] {J : K → Type} {y : (Σ k, J k) → Ω} (𝔐 : HodgeCpt Y S y)
end Reg
end PositivityTheory.HtPt.Gh


