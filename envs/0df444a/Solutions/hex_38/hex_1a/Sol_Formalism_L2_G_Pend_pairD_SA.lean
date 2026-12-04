-- Prove2me | solution 1 for Formalism.L2.G.Pend.pairD_SA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:50:29.564154+00:00
-- url     : https://prove2.me/submissions/773e83b5-0a03-4b73-b512-3686f2c4a869

import Definitions.hex_76.hex_c7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DelEquiv
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc
import Theorems.hex_19.hex_26.Thm_Formalism_L2_G_Pend_pr_sub
import Theorems.hex_0c.hex_b3.Thm_Formalism_L2_G_Pend_linS_LkB
import Theorems.hex_a8.hex_0a.Thm_Formalism_L2_G_Pend_lamB_eq
import Theorems.hex_9f.hex_8c.Thm_Formalism_L2_G_Pend_hGd_B
import Theorems.hex_05.hex_d2.Thm_Formalism_L2_G_Pend_pairD_eq_pr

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
theorem _root_.solution (Q : DA X Kc j) (f : MvPowerSeries (X.ZA j) Kc) :
    pairD X Kc j Q (SA X Kc j B f) = pairD X Kc j (lamB X Kc j B Q) f := by
  classical
  have h := pr_sub (LkB X Kc j B) (GoodDeg X j) (hGd_B X Kc j B) Q f
  rw [lamB_eq, (funext (linS_LkB X Kc j B) : linS (LkB X Kc j B) = actS X Kc j B)] at h
  rw [pairD_eq_pr, pairD_eq_pr]
  exact h
end Formalism.L2.G.Pend
