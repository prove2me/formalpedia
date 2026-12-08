-- Prove2me | Definitions.hex_58.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFundamentalSetChartPreimageFundamentalDomain
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFundamentalSetChartPreimageFundamentalDomain
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-08T00:17:16.071491+00:00
-- url     : https://prove2.me/theorems/58181f0f-797d-5b80-92e5-bafed828ecb3
-- title:
--   Is Fundamental Set Chart Preimage Fundamental Domain
-- statement:
--   Definitions and structural lemmas for Is Fundamental Set Chart Preimage Fundamental Domain, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsFundamentalSetChartPreimageFundamentalDomain.lean

import Mathlib
import Definitions.hex_c4.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBlockOrderedSumEquivTrueIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField MeasureTheory Formalism.DegreeFormula Formalism.MJ Formalism.UG Formalism.L2.Geo
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates GlobalTheory.HodgeDomain GlobalTheory.TrueCx GlobalTheory.FlagFibre
open scoped ComplexOrder ENNReal
namespace GlobalTheory.FlagFibre.FundPre
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
end GlobalTheory.FlagFibre.FundPre


