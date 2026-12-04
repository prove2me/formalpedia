-- Prove2me | solution 1 for Formalism.L2.KerInert.MMOnb.sum_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:21:39.889899+00:00
-- url     : https://prove2.me/submissions/02e400fa-e7d2-4059-a503-b3ac39f405cc

import Definitions.hex_d5.hex_b1.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMOnb
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_a2.hex_24.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GlobalOrthonormalBasisFour

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.MMOnb
variable {D : D7}
namespace Formalism.L2.KerInert.MMOnb
theorem _root_.solution {M : Type*} [AddCommMonoid M] (g : Fin 4 → M) : ∑ a : Fin 2, ∑ c : Fin 2, g (pos (a, c)) = ∑ j, g j := by
  rw [← Fintype.sum_prod_type' (fun a c => g (pos (a, c)))]
  exact Equiv.sum_comp pos g
end Formalism.L2.KerInert.MMOnb
