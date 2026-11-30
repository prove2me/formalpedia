-- Prove2me | Definitions.hex_3f.hex_1b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvGroupB
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvGroupB
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T13:29:16.723462+00:00
-- url     : https://prove2.me/theorems/3f1b330b-0694-5a8a-8606-4d1cba130ea5
-- title:
--   JInv Group B
-- statement:
--   Definitions and structural lemmas for JInv Group B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JInvGroupB.lean

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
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
namespace InvGrp
variable {k r : ℕ}
end InvGrp
end ReciprocityTheory.ChartRestriction.DS.Mult1


