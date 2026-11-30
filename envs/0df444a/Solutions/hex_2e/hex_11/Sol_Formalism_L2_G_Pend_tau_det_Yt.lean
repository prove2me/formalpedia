-- Prove2me | solution 1 for Formalism.L2.G.Pend.tau_det_Yt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:18:21.069847+00:00
-- url     : https://prove2.me/submissions/cd77a0d6-b674-4f1d-a6fa-6154c4bf2099

import Definitions.hex_76.hex_c7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DelEquiv
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc
import Theorems.hex_59.hex_35.Thm_Formalism_L2_G_Pend_lamB_YtMat
import Theorems.hex_1f.hex_db.Thm_Formalism_L2_G_Pend_det_map_cD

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
theorem _root_.solution (v : X.Pl) (s : Fin (X.G.P.n' v)) :
    lamB X Kc j (fun v => (B v)⁻¹) (YtMat X Kc j v s).det = cD X Kc j (ec X Kc j B v s) * (YtMat X Kc j v s).det := by
  rw [AlgHom.map_det]
  show ((YtMat X Kc j v s).map (lamB X Kc j fun v => (B v)⁻¹)).det = _
  rw [lamB_YtMat, Matrix.det_mul, det_map_cD, mul_comm]
  rfl
end Formalism.L2.G.Pend
