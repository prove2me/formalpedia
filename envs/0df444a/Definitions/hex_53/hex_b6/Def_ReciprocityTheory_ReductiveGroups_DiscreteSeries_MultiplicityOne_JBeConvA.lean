-- Prove2me | Definitions.hex_53.hex_b6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBeConvA
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBeConvA
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T04:31:17.754189+00:00
-- url     : https://prove2.me/theorems/53b6cef2-c1fd-458b-bb83-dae2aa71c511
-- title:
--   JBe Conv A
-- statement:
--   Definitions and structural lemmas for JBe Conv A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JBeConvA.lean

import Definitions.hex_f4.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDefs
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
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
open scoped ENNReal NNReal
namespace ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}
def bcPow (A : ℝ) (g : Mt k r) : ℝ≥0∞ := ENNReal.ofReal (gN (Matrix.of g : Mat k r) ^ (-A))
end ReciprocityTheory.ChartRestriction.DS.Mult1


