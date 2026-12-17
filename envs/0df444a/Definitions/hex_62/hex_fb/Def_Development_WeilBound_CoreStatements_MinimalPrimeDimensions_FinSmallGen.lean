-- Prove2me | Definitions.hex_62.hex_fb.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_FinSmallGen
-- name    : Development_WeilBound_CoreStatements_MinimalPrimeDimensions_FinSmallGen
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:22:16.722455+00:00
-- url     : https://prove2.me/theorems/62fb4a8d-f8b2-5bca-bd30-10ed7ee449a1
-- title:
--   Fin Small Gen
-- statement:
--   Definitions and structural lemmas for Fin Small Gen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/FinSmallGen.lean

import Mathlib
import Definitions.hex_71.hex_56.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_NvalLeOfMul
import Definitions.hex_08.hex_00.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_ExistsPointOfValGen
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
namespace ChowFormHeightComparison₂.RegularPointExistence
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
end ChowFormHeightComparison₂.RegularPointExistence


