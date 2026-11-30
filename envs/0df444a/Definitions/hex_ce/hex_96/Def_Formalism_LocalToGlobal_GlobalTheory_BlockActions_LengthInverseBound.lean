-- Prove2me | Definitions.hex_ce.hex_96.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_LengthInverseBound
-- name    : Formalism_LocalToGlobal_GlobalTheory_BlockActions_LengthInverseBound
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T08:11:39.135128+00:00
-- url     : https://prove2.me/theorems/ce9611ae-06f4-4121-8e07-33c08350c4ef
-- title:
--   Length Inverse Bound
-- statement:
--   Definitions and structural lemmas for Length Inverse Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/LengthInverseBound.lean

import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Mathlib
import Definitions.hex_66.hex_41.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_InvariantKernelTraceVanishes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.Br
open NumberField Formalism.UG
section Sesq
variable {E : Type} [Field E] {n : ℕ} (σ : E →+* E) (J : Matrix (Fin n) (Fin n) E)
end Sesq
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
end Formalism.L2.GlobalTheoryTheory.Br


