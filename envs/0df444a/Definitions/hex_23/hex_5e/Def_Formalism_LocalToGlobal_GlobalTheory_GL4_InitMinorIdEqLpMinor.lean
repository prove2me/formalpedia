-- Prove2me | Definitions.hex_23.hex_5e.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_InitMinorIdEqLpMinor
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL4_InitMinorIdEqLpMinor
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T19:06:53.672147+00:00
-- url     : https://prove2.me/theorems/235e5cc2-4584-5bd2-aa77-5359e457180b
-- title:
--   Init Minor Id Eq Lp Minor
-- statement:
--   Definitions and structural lemmas for Init Minor Id Eq Lp Minor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/InitMinorIdEqLpMinor.lean

import Definitions.hex_83.hex_b8.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ColAddGenCastSuccRename
import Definitions.hex_0a.hex_cf.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_XiNorm
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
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
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility
def detConst {m : ℕ} (ν : Fin (m + 1) → ℕ) (c : ℕ) : ℝ :=
  ∏ j ∈ Finset.range c, Formalism.BranchingDeterminantCap.xnC (m + 1) (Formalism.BranchingDeterminantCap.xnLam (fun s => ν s + j)) (m + 1)
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality


