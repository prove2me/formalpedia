-- Prove2me | Definitions.hex_20.hex_53.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_WeightedSieveThreeParameter
-- name    : ReciprocityTheory_AnalyticForms_RegularLocalRings_WeightedSieveThreeParameter
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T14:25:53.323339+00:00
-- url     : https://prove2.me/theorems/2053d421-5e1e-5c7b-8b1c-27f25fc8b637
-- title:
--   Weighted Sieve Three Parameter
-- statement:
--   Definitions and structural lemmas for Weighted Sieve Three Parameter, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/WeightedSieveThreeParameter.lean

import Definitions.hex_bf.hex_39.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ContinuousOnOfCharts
import Definitions.hex_eb.hex_30.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsClosedOfChartIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace ReciprocityTheory.AnForm.R
open MvPolynomial AlgebraicGeometry CategoryTheory
variable {K : Type} [Fintype K] [Nonempty K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {P D : Ideal (MvPolynomial (Σ k, ι k) ℂ)} {hP : IsMultiHomogIdeal P}
end ReciprocityTheory.AnForm.R


