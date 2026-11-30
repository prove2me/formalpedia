-- Prove2me | Definitions.hex_83.hex_b8.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ColAddGenCastSuccRename
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL4_ColAddGenCastSuccRename
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T16:56:47.693758+00:00
-- url     : https://prove2.me/theorems/83b84cc8-690c-424d-8533-bfd2b52b20c9
-- title:
--   Col Add Gen Cast Succ Rename
-- statement:
--   Definitions and structural lemmas for Col Add Gen Cast Succ Rename, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/ColAddGenCastSuccRename.lean

import Definitions.hex_60.hex_6a.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingLinkFamilyNormalised
import Definitions.hex_fc.hex_64.Def_Formalism_BranchSandwichDivisors_StatementW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility Formalism.MainNotions.flipTwoThree
def colEmb (r n : ℕ) : Fin r × Fin n → Fin r × Fin (n + 1) := fun v => (v.1, v.2.castSucc)
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
end


