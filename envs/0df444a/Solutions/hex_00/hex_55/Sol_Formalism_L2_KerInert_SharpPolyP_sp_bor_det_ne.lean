-- Prove2me | solution 1 for Formalism.L2.KerInert.SharpPolyP.sp_bor_det_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T18:24:57.258264+00:00
-- url     : https://prove2.me/submissions/45e1fc01-0619-4106-b026-bb6efabf9943

import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_a6.hex_14.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SharpPoly
import Theorems.hex_4d.hex_51.Thm_Formalism_L2_KerInert_SharpPolyP_sp_det_bor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.SharpPolyP
open Formalism.L2.Ker Formalism.L2.DIV Formalism.BasicNotions Formalism.L2.KerInert.SharpPolyP.Det
variable {ι : Type} [Fintype ι] {a : ℕ}
namespace Formalism.L2.KerInert.SharpPolyP
theorem _root_.solution {β : ι → Matrix (Fin a) (Fin a) ℂ} (hβ : IsBor β) (τ : ι) : (β τ).det ≠ 0 := by
  rw [sp_det_bor hβ]
  exact Finset.prod_ne_zero_iff.2 fun r _ => (hβ τ).2 r
end Formalism.L2.KerInert.SharpPolyP
