-- Prove2me | Definitions.hex_c0.hex_9c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_ToL2CongrOnUnitaryBis
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_ToL2CongrOnUnitaryBis
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-30T15:30:12.929157+00:00
-- url     : https://prove2.me/theorems/c09cb798-49b9-5759-8d42-18292cd6df7a
-- title:
--   To L2 Congr On Unitary Bis
-- statement:
--   Definitions and structural lemmas for To L2 Congr On Unitary Bis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/ToL2CongrOnUnitaryBis.lean

import Definitions.hex_e2.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_ImageLeClosGen
import Definitions.hex_d3.hex_a8.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IntegrableComplexContinuousBoundedSupport
import Definitions.hex_17.hex_89.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_IntOfBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped InnerProductSpace
namespace ReciprocityTheory.ChartRestriction.DS.Lap.QuotA
open ReciprocityTheory.ChartRestriction.DS
section Group
variable {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool}
end Group
section Per
variable {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool} {Vp : Type*} [NormedAddCommGroup Vp]
  [InnerProductSpace ℂ Vp] [CompleteSpace Vp]
end Per
section Fun
variable {n : ℕ} {ε : Fin n → Bool}
end Fun
end ReciprocityTheory.ChartRestriction.DS.Lap.QuotA


