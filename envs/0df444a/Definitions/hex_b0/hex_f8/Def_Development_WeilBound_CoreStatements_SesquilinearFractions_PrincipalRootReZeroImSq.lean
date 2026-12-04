-- Prove2me | Definitions.hex_b0.hex_f8.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_PrincipalRootReZeroImSq
-- name    : Development_WeilBound_CoreStatements_SesquilinearFractions_PrincipalRootReZeroImSq
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T21:35:34.178997+00:00
-- url     : https://prove2.me/theorems/b0f8c57f-f2e4-5eda-859c-fe63d90d055f
-- title:
--   Principal Root Re Zero Im Sq
-- statement:
--   Definitions and structural lemmas for Principal Root Re Zero Im Sq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/PrincipalRootReZeroImSq.lean

import Definitions.hex_64.hex_0c.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_CoefZeroOfPer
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
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexConjugate
noncomputable section
namespace PositivityTheory.Xgf.DPer
open scoped Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
end PositivityTheory.Xgf.DPer
end


