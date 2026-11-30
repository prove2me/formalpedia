-- Prove2me | Definitions.hex_eb.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsWeierstrassPSeriesAndSigmaStarQuotientSeri
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsWeierstrassPSeriesAndSigmaStarQuotientSeri
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T09:01:18.566075+00:00
-- url     : https://prove2.me/theorems/ebbba85e-e884-5fa1-8246-71d761be6c19
-- title:
--   Exists Weierstrass PSeries And Sigma Star Quotient Seri
-- statement:
--   Definitions and structural lemmas for Exists Weierstrass PSeries And Sigma Star Quotient Seri, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsWeierstrassPSeriesAndSigmaStarQuotientSeri.lean

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_ca.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionary
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.EvenTheta
open scoped BigOperators
open Filter Topology
noncomputable section
namespace GlobalTheory.WpSeries
abbrev tay (f : ℂ → ℂ) : PowerSeries ℂ := PowerSeries.mk (coef1 f)
variable {f g : ℂ → ℂ}
def sqWp (L : PeriodPair) (z : ℂ) : ℂ := 1 + z ^ 2 * L.weierstrassPExcept 0 z
end GlobalTheory.WpSeries


