-- Prove2me | solution 1 for Formalism.L2.Forms.fnInv_fnOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:04:54.597313+00:00
-- url     : https://prove2.me/submissions/fb7fdce6-bbde-42fd-9ae4-0274a9efb2e3

import Definitions.hex_6f.hex_88.Def_Formalism_LocalToGlobal_HermitianForms_TiedBr
import Definitions.hex_cd.hex_b7.Def_Formalism_LocalToGlobal_HermitianForms_TiedBrUnit
import Definitions.hex_09.hex_4a.Def_Formalism_LocalToGlobal_HermitianForms_FramesLemmas
import Definitions.hex_ec.hex_ab.Def_Formalism_LocalToGlobal_HermitianForms_TiedBrCo
import Theorems.hex_8b.hex_ed.Thm_Formalism_L2_Forms_fnOf_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Forms
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts
variable {ι : Type} [Fintype ι] {n : ℕ}
namespace Formalism.L2.Forms
theorem _root_.solution (G : ι → Matrix (Fin n) (Fin n) ℂ) (s : ι → ℤ) (M : ι → Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ τ, IsUnit (M τ).det) (P : MvPolynomial (ι × Fin n × Fin n) ℂ) : fnInv G s M (fnOf G s M P) = P := by
  classical
  unfold fnInv
  rw [dif_pos h]
  exact LinearMap.congr_fun (Classical.choose_spec (LinearMap.exists_leftInverse_of_injective (fnOf G s M)
      (LinearMap.ker_eq_bot.mpr (fnOf_injective G s M h)))) P
end Formalism.L2.Forms
