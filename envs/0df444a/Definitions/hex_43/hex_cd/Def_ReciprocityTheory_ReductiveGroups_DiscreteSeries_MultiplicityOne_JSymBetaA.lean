-- Prove2me | Definitions.hex_43.hex_cd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSymBetaA
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSymBetaA
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T04:09:08.804055+00:00
-- url     : https://prove2.me/theorems/43cd43ae-d161-418a-9604-6e2025616fd5
-- title:
--   JSym Beta A
-- statement:
--   Definitions and structural lemmas for JSym Beta A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JSymBetaA.lean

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
open MeasureTheory Matrix Filter Topology
open scoped ENNReal
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.SymBetaA
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
end ReciprocityTheory.ChartRestriction.DS.Mult1.SymBetaA


