-- Prove2me | Definitions.hex_6b.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_ContinuousGramX
-- name    : Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_ContinuousGramX
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T04:05:14.133607+00:00
-- url     : https://prove2.me/theorems/6b7eda47-5c89-46b4-97bc-60e0f1e24c92
-- title:
--   Continuous Gram X
-- statement:
--   Definitions and structural lemmas for Continuous Gram X, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/ContinuousGramX.lean

import Mathlib
import Definitions.hex_5a.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_HasDerivAtPhi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set Filter Topology MvPolynomial
namespace PositivityTheory.Rg.Sw.AbsSt.DF
open PositivityTheory.Rg.Sw
variable {m n : ℕ}
end PositivityTheory.Rg.Sw.AbsSt.DF


