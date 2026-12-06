-- Prove2me | Definitions.hex_a5.hex_d7.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_HasDeriv
-- name    : Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_HasDeriv
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T05:15:52.895475+00:00
-- url     : https://prove2.me/theorems/a5d7325a-0fa8-51e9-bc17-33e5de01369a
-- title:
--   Has Deriv
-- statement:
--   Definitions and structural lemmas for Has Deriv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/HasDeriv.lean

import Definitions.hex_f4.hex_18.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DCalcE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology MvPolynomial
namespace PositivityTheory.Rg.Sw.Glob
namespace DCalc2H
open DCalcH DCalcBH DCalcDH DCalcEH
variable {m n : ℕ}
end DCalc2H
end PositivityTheory.Rg.Sw.Glob
end


