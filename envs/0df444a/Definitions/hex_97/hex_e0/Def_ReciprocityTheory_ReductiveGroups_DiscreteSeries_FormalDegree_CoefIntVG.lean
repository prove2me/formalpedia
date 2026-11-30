-- Prove2me | Definitions.hex_97.hex_e0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_CoefIntVG
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_CoefIntVG
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T04:26:17.850314+00:00
-- url     : https://prove2.me/theorems/97e070db-34ce-438c-87ad-2b0717528046
-- title:
--   Coef Int VG
-- statement:
--   Definitions and structural lemmas for Coef Int VG, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/CoefIntVG.lean

import Definitions.hex_c0.hex_5f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_IntegrVGA
import Definitions.hex_14.hex_80.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_CoefOp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
namespace ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}
end ReciprocityTheory.ChartRestriction.DS


