-- Prove2me | Definitions.hex_4e.hex_fb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JDicho
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JDicho
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T04:29:00.366869+00:00
-- url     : https://prove2.me/theorems/4efb0e0f-4984-4be1-9de7-e685666879a4
-- title:
--   JDicho
-- statement:
--   Definitions and structural lemmas for JDicho, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JDicho.lean

import Definitions.hex_24.hex_66.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_TransposeUnitary
import Definitions.hex_6d.hex_c3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JDichoA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ComplexConjugate
open scoped InnerProductSpace
namespace ReciprocityTheory.ChartRestriction.DS.Mult1
open ConjugateHilbertSpace
end ReciprocityTheory.ChartRestriction.DS.Mult1


