-- Prove2me | Definitions.hex_29.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_HolParam
-- name    : Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_HolParam
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T02:59:33.70484+00:00
-- url     : https://prove2.me/theorems/2900d121-68ff-5dd0-9798-6c51ba01346f
-- title:
--   Hol Param
-- statement:
--   Definitions and structural lemmas for Hol Param, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/HolParam.lean

import Mathlib
import Definitions.hex_ba.hex_40.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_VacOut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric Complex
namespace PositivityTheory.Rg.Sw.AbsSt.HP
variable {X : Type} [TopologicalSpace X]
variable [MeasurableSpace X] [BorelSpace X]
end PositivityTheory.Rg.Sw.AbsSt.HP
namespace PositivityTheory.Rg.Sw.AbsSt
end PositivityTheory.Rg.Sw.AbsSt


