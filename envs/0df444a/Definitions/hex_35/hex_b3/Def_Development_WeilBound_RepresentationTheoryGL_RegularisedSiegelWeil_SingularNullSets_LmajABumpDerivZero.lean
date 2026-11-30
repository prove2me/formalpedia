-- Prove2me | Definitions.hex_35.hex_b3.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LmajABumpDerivZero
-- name    : Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LmajABumpDerivZero
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T10:46:29.362872+00:00
-- url     : https://prove2.me/theorems/35b387cb-cd1b-4bf1-9823-e258bce3610d
-- title:
--   Lmaj ABump Deriv Zero
-- statement:
--   Definitions and structural lemmas for Lmaj ABump Deriv Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LmajABumpDerivZero.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.Rg.Rsw.L.LMajor
open Metric
open scoped ContDiff
def lmajABump : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
end PositivityTheory.Rg.Rsw.L.LMajor
end


