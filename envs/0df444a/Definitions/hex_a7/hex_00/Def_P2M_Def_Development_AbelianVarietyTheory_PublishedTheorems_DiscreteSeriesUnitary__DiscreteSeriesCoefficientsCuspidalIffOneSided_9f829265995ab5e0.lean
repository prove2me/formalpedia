-- Prove2me | Definitions.hex_a7.hex_00.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesCoefficientsCuspidalIffOneSided_9f829265995ab5e0
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesCoefficientsCuspidalIffOneSided_9f829265995ab5e0
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T14:39:03.526306+00:00
-- url     : https://prove2.me/theorems/a700cc31-d04b-546b-a9a7-7647084dd4d2
-- title:
--   Discrete Series Coefficients Cuspidal Iff One Sided
-- statement:
--   Definitions and structural lemmas for Discrete Series Coefficients Cuspidal Iff One Sided, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/DiscreteSeriesUnitary₂/DiscreteSeriesCoefficientsCuspidalIffOneSided.lean

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec
open scoped InnerProductSpace
noncomputable section
namespace GlobalTheory.Published
def DiscreteSeriesCoefficientsCuspidal : Prop := GlobalTheory.Dec.CoefCusp
namespace CoefficientsCuspidal
variable {n : ℕ} {ε : Fin n → Bool}
def conjH (g : UJ ε) : UJ ε ≃ₜ UJ ε := (Homeomorph.mulLeft g).trans (Homeomorph.mulRight g⁻¹)
end CoefficientsCuspidal
end GlobalTheory.Published


