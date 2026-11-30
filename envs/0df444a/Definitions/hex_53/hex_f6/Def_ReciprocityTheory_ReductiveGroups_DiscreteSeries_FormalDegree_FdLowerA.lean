-- Prove2me | Definitions.hex_53.hex_f6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdLowerA
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdLowerA
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T15:28:22.189133+00:00
-- url     : https://prove2.me/theorems/53f6f0e1-0f64-5c07-80a8-2a5f7d05831d
-- title:
--   Fd Lower A
-- statement:
--   Definitions and structural lemmas for Fd Lower A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/FdLowerA.lean

import Definitions.hex_0f.hex_2e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_IntegrableOfContinuousCompact
import Definitions.hex_47.hex_ed.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_JacobianLeExp
import Definitions.hex_50.hex_1c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdScale
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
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
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
end ReciprocityTheory.ChartRestriction.DS


