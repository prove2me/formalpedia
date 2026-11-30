-- Prove2me | Definitions.hex_ac.hex_05.Def_Development_WeilBound_CoreStatements_FlagImmersions_EqOfSpecializesGenPt
-- name    : Development_WeilBound_CoreStatements_FlagImmersions_EqOfSpecializesGenPt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T08:46:23.733516+00:00
-- url     : https://prove2.me/theorems/ac0573f8-374f-542d-b8d0-cdacc63a2b40
-- title:
--   Eq Of Specializes Gen Pt
-- statement:
--   Definitions and structural lemmas for Eq Of Specializes Gen Pt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/EqOfSpecializesGenPt.lean

import Mathlib
import Definitions.hex_42.hex_ab.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SplitComps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
namespace RootFieldNumerics
section General
variable {X : Scheme.{0}} {Ω Ω' : Type} [Field Ω] [Field Ω']
end General
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l}
end RootFieldNumerics


