-- Prove2me | Definitions.hex_00.hex_e4.Def_Formalism_SubspaceCounting_SubspaceCountingProofs_TailSums
-- name    : Formalism_SubspaceCounting_SubspaceCountingProofs_TailSums
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-22T18:12:57.245041+00:00
-- url     : https://prove2.me/theorems/00e44a03-1d95-49bd-b9c3-834661d3b5ae
-- title:
--   Tail Sums
-- statement:
--   Definitions and structural lemmas for Tail Sums, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SubspaceCounting/SubspaceCountingProofs/TailSums.lean

import Definitions.hex_ae.hex_57.Def_Formalism_SubspaceCounting_StatementC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.G0
namespace TailSumsP
def cnt (steps : List (Option ℕ)) (i j : ℕ) : ℕ :=
  (((steps.drop i).take (j - i)).filterMap id).length
end TailSumsP
end Formalism.G0


