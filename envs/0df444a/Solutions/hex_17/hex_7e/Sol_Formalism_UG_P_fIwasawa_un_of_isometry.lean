-- Prove2me | solution 1 for Formalism.UG.P.fIwasawa_un_of_isometry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-24T11:50:08.371591+00:00
-- url     : https://prove2.me/submissions/4dfd71ec-8dc8-478d-95d9-3269b2a796ef

import Definitions.hex_44.hex_d5.Def_Formalism_SatakeDualWeyl_StatementF
import Definitions.hex_1c.hex_f5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SphericalA
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_f2.hex_b4.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_FIwasawaA
import Theorems.hex_ea.hex_a9.Thm_Formalism_UG_P_fIwasawa_gram
import Theorems.hex_3b.hex_62.Thm_Formalism_UG_P_fIwasawa_H_single_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.UG Matrix
open Formalism Formalism.UG Formalism.UG.P
variable {L : Type} [Field L] (σ : L →+* L) {n : ℕ}
namespace Formalism.UG.P
theorem _root_.solution (M : Matrix (Fin n) (Fin n) L)
    (h : ∀ x y, fIwasawaH σ (M *ᵥ x) (M *ᵥ y) = fIwasawaH σ x y) : fIwasawaUn σ M := by
  have hc : ∀ a : Fin n, (fun i => M i a) = M *ᵥ Pi.single a 1 := by
    intro a; ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  unfold fIwasawaUn
  ext a b
  rw [fIwasawa_gram, hc a, hc b, h, fIwasawa_H_single_left, fIwasawa_antiJ]
  by_cases hb : b = Fin.rev a
  · subst hb; simp
  · simp [Pi.single_apply, hb, Ne.symm hb]
end Formalism.UG.P
