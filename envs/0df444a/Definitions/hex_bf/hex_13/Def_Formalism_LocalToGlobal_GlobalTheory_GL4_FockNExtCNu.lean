-- Prove2me | Definitions.hex_bf.hex_13.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_FockNExtCNu
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL4_FockNExtCNu
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T15:05:31.814732+00:00
-- url     : https://prove2.me/theorems/bf1376b0-46bd-5835-a8ea-5dfce7c88969
-- title:
--   Fock NExt CNu
-- statement:
--   Definitions and structural lemmas for Fock NExt CNu, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/FockNExtCNu.lean

import Definitions.hex_bf.hex_59.Def_Formalism_LocalToGlobal_Columns_MultiFactorialEqTripleProd
import Definitions.hex_f2.hex_29.Def_Formalism_SharpRestriction_GlobalSchurBounds_SlopeMaxOpenOfHookTwoLeV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.L2.Col Formalism.MainNotions.flipTwoThree Formalism.L2.DIV
section Mono
variable {ι : Type} [Fintype ι] {n : ℕ}
def monCnu (lam : ι → DomWeight n) : ℝ := ((n : ℝ) ^ (∑ τ, dW (lam τ)) * ∏ τ, cNu (lam τ).natW)⁻¹
end Mono
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
end


