-- Prove2me | Definitions.hex_9b.hex_95.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_KsTraceSingle
-- name    : Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_KsTraceSingle
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T04:11:49.210567+00:00
-- url     : https://prove2.me/theorems/9b9597b3-e86b-54be-96fc-239e2fc2441a
-- title:
--   Ks Trace Single
-- statement:
--   Definitions and structural lemmas for Ks Trace Single, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/KsTraceSingle.lean

import Mathlib
import Definitions.hex_4e.hex_bf.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_FdProps
import Definitions.hex_ba.hex_8a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_SecondUnitaryBlockOfPair
import Definitions.hex_b4.hex_97.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_NormDetFirstBlockCompact
import Definitions.hex_aa.hex_ae.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_ScalarSectionCompactBlockInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
namespace PositivityTheory.Rg.Sw.HSt
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs PositivityTheory.Rg.Sw.AbsSt
variable {n : ℕ}
end PositivityTheory.Rg.Sw.HSt


