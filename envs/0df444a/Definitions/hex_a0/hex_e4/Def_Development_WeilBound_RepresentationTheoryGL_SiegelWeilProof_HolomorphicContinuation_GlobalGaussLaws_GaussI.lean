-- Prove2me | Definitions.hex_a0.hex_e4.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GaussI
-- name    : Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GaussI
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:51:03.240651+00:00
-- url     : https://prove2.me/theorems/a0e4fb26-b4e0-53df-ac77-6d1880361752
-- title:
--   Gauss I
-- statement:
--   Definitions and structural lemmas for Gauss I, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/GaussI.lean

import Definitions.hex_e7.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GaussG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix ComplexOrder
open Matrix
namespace PositivityTheory.Rg.Sw.Glob
open GaussH
variable {n : ℕ}
end PositivityTheory.Rg.Sw.Glob


