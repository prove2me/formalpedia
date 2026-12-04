-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.TemperedBoundGL3.cell_preimage_mem_domain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T18:24:20.803796+00:00
-- url     : https://prove2.me/submissions/620864a2-e067-4d8e-8380-0ba5aa920512

import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Definitions.hex_9b.hex_24.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HasFDerivAtFsvOther
import Definitions.hex_1d.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MemLevelZeroOfMemGroup
import Definitions.hex_82.hex_e8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ResGDifferentiableAt
import Definitions.hex_df.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianInvariantCellAction
import Theorems.hex_a9.hex_50.Thm_Formalism_FourierDecayAlt_P_Fr5_w1
import Theorems.hex_63.hex_71.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_succ
import Theorems.hex_6b.hex_ce.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_succ
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_c1.hex_f7.Thm_Formalism_FourierDecayAlt_P_Qx6_wCell_succ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.TemperedBoundGL3
noncomputable section
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.TemperedBoundGL3
theorem _root_.solution {D : Set (Mx k r)} {c : Fin r → ℂ} (l : Fin r) {g : Mx k r}
    (hg : wCell k r l.succ c * g ∈ D) : g ∈ Qx6.Dc1 l (Qx6.Dcell D l.castSucc c) c := by
  show wCell k r l.castSucc c * (w1 k r l (c l) * g) ∈ D
  rw [← Matrix.mul_assoc, ← Qx6.wCell_succ]
  exact hg
end Formalism.FourierDecayAlt.P.CutMP.TemperedBoundGL3
