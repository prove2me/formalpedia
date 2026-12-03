-- Prove2me | Definitions.hex_cd.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMixedSectionStep
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMixedSectionStep
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-02T23:19:01.329896+00:00
-- url     : https://prove2.me/theorems/cd75b35c-8df3-5a7f-9efa-7ad8b2170e29
-- title:
--   PMixed Section Step
-- statement:
--   Definitions and structural lemmas for PMixed Section Step, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PMixedSectionStep.lean

import Mathlib
import Definitions.hex_4c.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsMixedSectionStep
import Definitions.hex_93.hex_ab.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSmallSectionMixed
import Definitions.hex_9b.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsIntegralAgainstPositive
import Definitions.hex_53.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsZCombExpand
import Definitions.hex_c1.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallSectionMixed
import Definitions.hex_57.hex_7e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PShiftNefBig
import Definitions.hex_e0.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PZCombLimit
import Definitions.hex_f4.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsArith
import Definitions.hex_ea.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_NotLtLtOfMemMinimalPrimes
import Definitions.hex_7d.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_KleimanSt
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2
namespace MixedSectionInduction
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
end MixedSectionInduction
end GroundTheory.Heights₂.Heights.HilbertSamuel


