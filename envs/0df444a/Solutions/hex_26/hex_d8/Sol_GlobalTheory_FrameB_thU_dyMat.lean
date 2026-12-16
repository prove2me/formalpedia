-- Prove2me | solution 1 for GlobalTheory.FrameB.thU_dyMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T08:23:35.345034+00:00
-- url     : https://prove2.me/submissions/59626dd4-4dd1-4ff7-9f87-437e60ec2989

import Mathlib
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc
import Definitions.hex_f6.hex_93.Def_Formalism_LocalToGlobal_InertKernelTheory_SubBSplit
import Definitions.hex_49.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EquivFrameBTheta
import Theorems.hex_50.hex_4d.Thm_GlobalTheory_FrameB_thU_dMat
import Theorems.hex_50.hex_c5.Thm_GlobalTheory_FrameB_thU_yMat
import Theorems.hex_13.hex_29.Thm_SumOrbCW_NN_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Finset
noncomputable section
open GlobalTheory GlobalTheory.FrameB
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra X.G.Kf Kc] (j : ℕ)
variable (U W : ∀ v : X.Pl, Fin (X.G.P.n' v) → Matrix (Fin (NN X.G.P.m X.t (j + 1))) (Fin (NN X.G.P.m X.t (j + 1))) Kc)
namespace GlobalTheory.FrameB
theorem _root_.solution (v : X.Pl) (s : Fin (X.G.P.n' v)) :
    (dyMat X Kc j v s).map (thU X Kc j U) =
      (dMat X Kc j v s * (U v s).map (cD X Kc j) * yMat X Kc j v s).submatrix id (Fin.castLE (NN_le X j)) := by
  unfold dyMat
  rw [← Matrix.submatrix_map, Matrix.map_mul, thU_dMat, thU_yMat]
end GlobalTheory.FrameB
