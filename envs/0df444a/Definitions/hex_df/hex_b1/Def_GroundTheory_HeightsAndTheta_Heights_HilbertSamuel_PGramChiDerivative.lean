-- Prove2me | Definitions.hex_df.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGramChiDerivative
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGramChiDerivative
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T15:20:29.095327+00:00
-- url     : https://prove2.me/theorems/dfb12449-e4bd-4416-9229-f3c99cf356ce
-- title:
--   PGram Chi Derivative
-- statement:
--   Definitions and structural lemmas for PGram Chi Derivative, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGramChiDerivative.lean

import Mathlib
import Definitions.hex_f7.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGramChiDerivative
import Definitions.hex_88.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PIntegralOfBergman
import Definitions.hex_5d.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMetricChange
import Definitions.hex_76.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_HasDerivAtDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MeasureTheory Set Filter Topology Metric ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M IntegralOfBergman
open scoped ComplexConjugate InnerProductSpace Matrix ComplexOrder
noncomputable section
namespace GramChiDerivative
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X} {L : HolLineBundle A}
variable [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
end GramChiDerivative
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


