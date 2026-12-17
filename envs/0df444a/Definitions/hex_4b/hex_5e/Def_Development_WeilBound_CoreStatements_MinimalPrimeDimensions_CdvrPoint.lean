-- Prove2me | Definitions.hex_4b.hex_5e.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_CdvrPoint
-- name    : Development_WeilBound_CoreStatements_MinimalPrimeDimensions_CdvrPoint
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:04:31.540478+00:00
-- url     : https://prove2.me/theorems/4b5e64eb-7aa6-507a-9256-ac8cee5f68d7
-- title:
--   Cdvr Point
-- statement:
--   Definitions and structural lemmas for Cdvr Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/CdvrPoint.lean

import Mathlib
import Definitions.hex_71.hex_56.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_NvalLeOfMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SmallFin
namespace ChowFormHeightComparison₂.SmallGenerators
section Main
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
end Main
end ChowFormHeightComparison₂.SmallGenerators


