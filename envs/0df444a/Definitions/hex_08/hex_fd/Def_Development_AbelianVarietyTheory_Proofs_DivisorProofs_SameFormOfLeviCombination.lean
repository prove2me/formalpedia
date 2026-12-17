-- Prove2me | Definitions.hex_08.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SameFormOfLeviCombination
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SameFormOfLeviCombination
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:56:36.26429+00:00
-- url     : https://prove2.me/theorems/08fdcf78-2645-5e61-b035-85baf1f27ed2
-- title:
--   Same Form Of Levi Combination
-- statement:
--   Definitions and structural lemmas for Same Form Of Levi Combination, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SameFormOfLeviCombination.lean

import Mathlib
import Definitions.hex_fe.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGradedOfDivisors
import Definitions.hex_f8.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviAtLinearCombinationPotential
import Definitions.hex_26.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HessianEqOfLeviFormEqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.ChernWeilLine
open ReciprocityTheory.L2DbarEstimates (V)
open scoped Classical
namespace GlobalTheory.ChernWeilLine
end GlobalTheory.ChernWeilLine


