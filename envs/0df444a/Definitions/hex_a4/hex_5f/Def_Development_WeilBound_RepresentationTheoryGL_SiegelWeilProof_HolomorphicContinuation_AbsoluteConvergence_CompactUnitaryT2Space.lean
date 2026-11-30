-- Prove2me | Definitions.hex_a4.hex_5f.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_CompactUnitaryT2Space
-- name    : Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_CompactUnitaryT2Space
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T04:25:38.765039+00:00
-- url     : https://prove2.me/theorems/a45f5d9c-eb5d-5328-9627-54b14ce41b16
-- title:
--   Compact Unitary T2 Space
-- statement:
--   Definitions and structural lemmas for Compact Unitary T2 Space, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/CompactUnitaryT2Space.lean

import Mathlib
import Definitions.hex_3e.hex_b7.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_RootsBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal
namespace PositivityTheory.Rg.Sw.AbsSt
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt.Vac
end PositivityTheory.Rg.Sw.AbsSt


