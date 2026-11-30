-- Prove2me | Definitions.hex_69.hex_ee.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_DerivSmulConstAll
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_DerivSmulConstAll
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T09:43:22.890632+00:00
-- url     : https://prove2.me/theorems/69ee7cf4-54fd-4dd0-b393-bdbd71420ada
-- title:
--   Deriv Smul Const All
-- statement:
--   Definitions and structural lemmas for Deriv Smul Const All, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/DerivSmulConstAll.lean

import Definitions.hex_c4.hex_44.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StCut1p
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
namespace ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
namespace SmulConstantLinearity
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
end SmulConstantLinearity
end ReciprocityTheory.ChartRestriction.DS.Mult1


