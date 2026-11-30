-- Prove2me | Definitions.hex_7f.hex_0f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_SandwichA
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_SandwichA
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-30T17:06:03.962203+00:00
-- url     : https://prove2.me/theorems/7f0f46be-52bf-528a-97a0-45d241a67181
-- title:
--   Sandwich A
-- statement:
--   Definitions and structural lemmas for Sandwich A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/SandwichA.lean

import Definitions.hex_eb.hex_23.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CcARatioZero
import Definitions.hex_fd.hex_41.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_Weighted
import Definitions.hex_64.hex_7b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_EquivSigLamOfIsDS
import Definitions.hex_21.hex_4e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_IsDSSigLam
import Definitions.hex_36.hex_9d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_InfChar
import Definitions.hex_79.hex_71.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PsiPos
import Definitions.hex_47.hex_25.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdegTransfer
import Definitions.hex_78.hex_fb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_Integr
import Definitions.hex_cf.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_GelfandG
import Definitions.hex_0c.hex_9d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PsiMExpFormula
import Definitions.hex_02.hex_8c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ExistsMu
import Definitions.hex_65.hex_6a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Exists
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped InnerProductSpace
namespace ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
end ReciprocityTheory.ChartRestriction.DS


