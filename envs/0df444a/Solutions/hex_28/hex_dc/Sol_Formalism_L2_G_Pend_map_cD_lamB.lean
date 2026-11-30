-- Prove2me | solution 1 for Formalism.L2.G.Pend.map_cD_lamB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T17:21:32.808133+00:00
-- url     : https://prove2.me/submissions/47a59194-b2f4-45b2-b974-709e7dbd985e

import Definitions.hex_76.hex_c7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DelEquiv
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc
import Theorems.hex_15.hex_ba.Thm_Formalism_L2_G_Pend_lamB_cD

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra (K0 p) Kc] [Algebra X.G.Kf Kc]
  (j : ℕ) (B : ∀ v : X.Pl, GL (Fin ((X.Pj j).m + 1)) (X.G.P.Qq v))
namespace Formalism.L2.G.Pend
theorem _root_.solution {n n' : Type} (M : Matrix n n' Kc) :
    (M.map (cD X Kc j)).map (lamB X Kc j B) = M.map (cD X Kc j) :=
  Matrix.ext fun a b => by rw [Matrix.map_apply, Matrix.map_apply, lamB_cD]
end Formalism.L2.G.Pend
