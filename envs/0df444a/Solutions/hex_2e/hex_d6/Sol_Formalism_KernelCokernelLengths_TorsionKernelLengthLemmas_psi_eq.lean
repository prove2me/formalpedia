-- Prove2me | solution 1 for Formalism.KernelCokernelLengths.TorsionKernelLengthLemmas.psi_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T21:03:24.832403+00:00
-- url     : https://prove2.me/submissions/c3cf0884-993f-4d48-9cf1-a7c89fc8c8a1

import Definitions.hex_73.hex_38.Def_Formalism_JumpKernelCokernel_Statement
import Definitions.hex_3b.hex_8c.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_TorsKer
import Theorems.hex_b8.hex_96.Thm_Formalism_KernelCokernelLengths_TorsionKernelLengthLemmas_alg_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.KernelCokernelLengths Formalism.KernelCokernelLengths.TorsionKernelLengthLemmas
open PowerSeries
variable {O : Type} [CommRing O] (ℓ : O) (n k : ℕ)
namespace Formalism.KernelCokernelLengths.TorsionKernelLengthLemmas
theorem _root_.solution (P : Polynomial O) : ψ ℓ n k P = Ideal.Quotient.mk (J ℓ n k) (P : PowerSeries O) := by
  have h : ψ ℓ n k = (Ideal.Quotient.mk (J ℓ n k)).comp (Polynomial.coeToPowerSeries.ringHom) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [alg_eq]
    · simp
  rw [h]
  rfl
end Formalism.KernelCokernelLengths.TorsionKernelLengthLemmas
