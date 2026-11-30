-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Ent.prod_lpF_eq_hw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:53:13.042139+00:00
-- url     : https://prove2.me/submissions/216fc42b-725a-4268-886b-0dde5f51b9cc

import Definitions.hex_24.hex_2e.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_WeylComplementInDetCoeffSpan
import Definitions.hex_3a.hex_e8.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_WeylComplementDetCoeffSpan
import Theorems.hex_ff.hex_14.Thm_Formalism_L2_PairingIndexBounds_Ent_prod_fin_count
import Theorems.hex_3f.hex_a8.Thm_Formalism_L2_PairingIndexBounds_Ent_lpF_zero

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
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS Formalism.L2.G.Pend
variable {R : Type} [CommRing R] {n : ℕ}
namespace Formalism.L2.PairingIndexBounds.Ent
theorem _root_.solution (ν : Fin n → ℕ) (c : ℕ) (g : Fin c → ℕ) (hg : ∀ k, g k ≤ n)
    (hcount : ∀ s : Fin n, (Finset.univ.filter fun k : Fin c => g k = s.val + 1).card = ν s - nuNext ν s) :
    ∏ k : Fin c, lpF R n (g k) = hw R le_rfl ν := by
  rw [prod_fin_count g hg (lpF R n) lpF_zero]
  unfold hw
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [hcount s, lpF, dif_pos (show s.val + 1 ≤ n from s.isLt)]
end Formalism.L2.PairingIndexBounds.Ent
