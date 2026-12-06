-- Prove2me | Definitions.hex_ca.hex_81.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DCalcC
-- name    : Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DCalcC
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T22:44:21.622278+00:00
-- url     : https://prove2.me/theorems/ca81e14b-3637-5f34-8fbd-973ced75a0c5
-- title:
--   DCalc C
-- statement:
--   Definitions and structural lemmas for DCalc C, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DCalcC.lean

import Definitions.hex_c6.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DCalcB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MvPolynomial
namespace PositivityTheory.Rg.Sw.Glob
namespace DCalcCH
open DCalcH DCalcBH
variable {m n : ℕ}
end DCalcCH
end PositivityTheory.Rg.Sw.Glob


