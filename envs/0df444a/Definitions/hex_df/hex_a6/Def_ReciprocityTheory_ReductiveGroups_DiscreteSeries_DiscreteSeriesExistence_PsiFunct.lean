-- Prove2me | Definitions.hex_df.hex_a6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PsiFunct
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PsiFunct
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-30T16:00:02.465605+00:00
-- url     : https://prove2.me/theorems/dfa64099-f776-58b9-95ff-c9bd09c8bfd8
-- title:
--   Psi Funct
-- statement:
--   Definitions and structural lemmas for Psi Funct, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/PsiFunct.lean

import Definitions.hex_98.hex_bb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_FormulaF
import Definitions.hex_52.hex_77.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PsiExistsOfFormula
import Definitions.hex_5e.hex_a0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_FunctA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
namespace ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
end ReciprocityTheory.ChartRestriction.DS


