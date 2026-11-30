-- Prove2me | Definitions.hex_3b.hex_59.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_Sandwich
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_Sandwich
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-30T17:07:18.559493+00:00
-- url     : https://prove2.me/theorems/3b59180a-fd2b-5d71-be3a-d23e732a1b93
-- title:
--   Sandwich
-- statement:
--   Definitions and structural lemmas for Sandwich, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/Sandwich.lean

import Definitions.hex_16.hex_6e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_Residue
import Definitions.hex_0a.hex_3d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_Transported
import Definitions.hex_7f.hex_0f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_SandwichA
import Definitions.hex_1b.hex_0b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PsiExistsStatement
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
namespace ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
open MeasureTheory
end ReciprocityTheory.ChartRestriction.DS


