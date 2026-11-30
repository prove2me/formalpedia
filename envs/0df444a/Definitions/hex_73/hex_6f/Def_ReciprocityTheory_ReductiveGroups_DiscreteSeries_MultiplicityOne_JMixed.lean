-- Prove2me | Definitions.hex_73.hex_6f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JMixed
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JMixed
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T13:29:40.448149+00:00
-- url     : https://prove2.me/theorems/736fe1cb-e10a-5f5a-8969-cb6869fd3f2f
-- title:
--   JMixed
-- statement:
--   Definitions and structural lemmas for JMixed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JMixed.lean

import Definitions.hex_b6.hex_b9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JMixedA
import Definitions.hex_46.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSchurG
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
open scoped ENNReal ComplexConjugate InnerProductSpace
namespace ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ConjugateNormInequalities MixedNormBounds
end ReciprocityTheory.ChartRestriction.DS.Mult1


