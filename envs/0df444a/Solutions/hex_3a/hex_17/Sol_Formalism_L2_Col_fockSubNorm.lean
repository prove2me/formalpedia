-- Prove2me | solution 1 for Formalism.L2.Col.fockSubNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:50:29.477917+00:00
-- url     : https://prove2.me/submissions/bbb20e21-8054-4ebf-be08-6b8c2e278f0f

import Mathlib
import Definitions.hex_e4.hex_bb.Def_Formalism_LocalToGlobal_Columns_CoefficientMapHeightBound
import Definitions.hex_f5.hex_e4.Def_Formalism_LocalToGlobal_Columns_FockNormSubstitutionBound
import Theorems.hex_76.hex_5c.Thm_Formalism_L2_Col_fock_norm_substitution_bound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
variable {ι : Type} [Fintype ι] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution : FockSubNorm := fun ι _ n U d F hF => fock_norm_substitution_bound U _ d rfl F hF
end Formalism.L2.Col
