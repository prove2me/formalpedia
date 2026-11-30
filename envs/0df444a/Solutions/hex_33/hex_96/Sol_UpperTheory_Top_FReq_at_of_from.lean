-- Prove2me | solution 1 for UpperTheory.Top.FReq.at_of_from
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:45:33.038688+00:00
-- url     : https://prove2.me/submissions/e6650eb2-3027-4502-92d4-45ed2adba8c2

import Definitions.hex_17.hex_94.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AuxiliaryPrimeMemAvoidedPrimes
import Definitions.hex_1c.hex_d5.Def_Development_AutomorphicArithmetic_CharacterBoxes_TwistForm
import Definitions.hex_41.hex_86.Def_Development_AutomorphicArithmetic_CharacterBoxes_Supply
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_EX_Pt_From_field


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.Top
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.HC GlobalTheory.EX
open UpperTheory.Top.FReq
variable (G : FReq)
namespace UpperTheory.Top.FReq
theorem _root_.solution {C : FC} {p : Pt C} {R : Ranks} {H : Host R} {a b : R.A → ℤ} {M : ℕ} {c : Fin M → Fin (R.k - 2) → Bool}
    {u0 : ℕ} (h : p.From H a b c u0) (hG : G p.L.sc R.toFrame H.toHostAx H.TT R.t) : G.At p.L := by
  have h1 := h.1
  have h2 := h.field
  have h3 := h.2.1
  subst h1
  have h4 : p.D.host.TT = H.TT := Finset.image_injective (Formalism.HC.Frame.A.val_injective _) h3
  unfold At
  rw [eq_of_heq h2, h4]
  exact hG
end UpperTheory.Top.FReq
