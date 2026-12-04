-- Prove2me | solution 1 for Formalism.L2.KerInert.ie_lamC_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:08:58.843315+00:00
-- url     : https://prove2.me/submissions/a408ab9f-7240-4416-a225-13fedd281840

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_35.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntEasy
import Theorems.hex_18.hex_e5.Thm_Formalism_L2_KerInert_ie_lamC_of_mem
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
variable {D : D7} {N N' : ℕ}
variable {p : ℕ} [Fact p.Prime]
namespace Formalism.L2.KerInert
theorem _root_.solution (lam : Qbar →+* ℂ_[p]) {x y : ℂ} (hx : x ∈ Qbar) (hy : y ∈ Qbar) :
    lamC lam (x * y) = lamC lam x * lamC lam y := by
  rw [ie_lamC_of_mem lam hx, ie_lamC_of_mem lam hy, ie_lamC_of_mem lam (mul_mem hx hy), ← map_mul]
  rfl
end Formalism.L2.KerInert
