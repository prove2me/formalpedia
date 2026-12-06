-- Prove2me | Definitions.hex_f4.hex_18.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DCalcE
-- name    : Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DCalcE
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:10:29.74572+00:00
-- url     : https://prove2.me/theorems/f418f41e-d6b9-50b4-89a7-2068651cd1e2
-- title:
--   DCalc E
-- statement:
--   Definitions and structural lemmas for DCalc E, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DCalcE.lean

import Definitions.hex_3c.hex_1d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DCalcD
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
namespace DCalcEH
open DCalcH DCalcBH DCalcDH
variable {m n : ℕ}
end DCalcEH
end PositivityTheory.Rg.Sw.Glob


