-- Prove2me | Definitions.hex_31.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PPolynomialInWeights
-- name    : GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PPolynomialInWeights
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T11:02:03.19427+00:00
-- url     : https://prove2.me/theorems/31c91e8c-b948-5015-af34-ff05a02012e5
-- title:
--   PPolynomial In Weights
-- statement:
--   Definitions and structural lemmas for PPolynomial In Weights, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PPolynomialInWeights.lean

import Mathlib
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_5a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceStatements
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory
open ReciprocityTheory.AnForm (hessC maDens mdisc)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential mInt ChartPartition locDens integralWith
  MIntegrable)
noncomputable section
section Expansion
variable {D : ℕ} {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι]
end Expansion
end
end GroundTheory.Heights₂.Heights.AnalyticLimit


