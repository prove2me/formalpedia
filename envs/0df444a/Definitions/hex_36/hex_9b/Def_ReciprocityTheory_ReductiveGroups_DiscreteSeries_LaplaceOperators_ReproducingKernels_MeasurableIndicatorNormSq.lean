-- Prove2me | Definitions.hex_36.hex_9b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_MeasurableIndicatorNormSq
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_MeasurableIndicatorNormSq
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T04:24:25.500224+00:00
-- url     : https://prove2.me/theorems/369bade5-e5a9-42e1-a236-290fd877fef5
-- title:
--   Measurable Indicator Norm Sq
-- statement:
--   Definitions and structural lemmas for Measurable Indicator Norm Sq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/ReproducingKernels/MeasurableIndicatorNormSq.lean

import Definitions.hex_84.hex_ac.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_ReproCoreStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
namespace ReciprocityTheory.ChartRestriction.DS.Lap.S0.Fwd
open Formalism.QuantumDeterminants
end ReciprocityTheory.ChartRestriction.DS.Lap.S0.Fwd


