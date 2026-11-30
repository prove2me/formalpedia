-- Prove2me | Definitions.hex_d5.hex_a1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_PoleMatchA
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_PoleMatchA
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-30T17:02:32.248018+00:00
-- url     : https://prove2.me/theorems/d5a124dc-0e3d-5926-ab2a-b47dfbe60ad0
-- title:
--   Pole Match A
-- statement:
--   Definitions and structural lemmas for Pole Match A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/PoleMatchA.lean

import Definitions.hex_9e.hex_28.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TraceFormula
import Definitions.hex_be.hex_6d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_MomentMatch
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
section Generic
variable {W : Type*} [AddCommGroup W] [Module ℂ W]
end Generic
end ReciprocityTheory.ChartRestriction.DS


