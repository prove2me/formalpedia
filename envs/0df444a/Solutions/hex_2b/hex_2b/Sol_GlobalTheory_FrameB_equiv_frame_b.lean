-- Prove2me | solution 1 for GlobalTheory.FrameB.equiv_frame_b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:02:45.971581+00:00
-- url     : https://prove2.me/submissions/60153f74-9562-4cdd-9a64-457fa5dd02ad

import Mathlib
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc
import Definitions.hex_f6.hex_93.Def_Formalism_LocalToGlobal_InertKernelTheory_SubBSplit
import Definitions.hex_49.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EquivFrameBTheta
import Theorems.hex_16.hex_b8.Thm_GlobalTheory_FrameB_thU_polDel
import Theorems.hex_30.hex_af.Thm_GlobalTheory_FrameB_coeff_cD_mapT
import Theorems.hex_76.hex_2f.Thm_GlobalTheory_FrameB_trSub_vOf
import Theorems.hex_57.hex_47.Thm_GlobalTheory_FrameB_frRel_vOf
import Theorems.hex_56.hex_e3.Thm_GlobalTheory_FrameB_wV_det_ne
import Theorems.hex_59.hex_a4.Thm_GlobalTheory_FrameB_kV_ne
import Theorems.hex_04.hex_26.Thm_GlobalTheory_FrameB_uV_unit
import Theorems.hex_7e.hex_dc.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_fd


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
open Formalism.L2.KerInert.SecondKernelHermitian
variable {p : ℕ} [Fact p.Prime] {X : Sys p} {D : Formalism.BasicNotions.D7}
namespace GlobalTheory.FrameB
theorem _root_.solution (Y : Pend X) (fd : Formalism.L2.PairingIndexBounds.F.FData X D) (c : Y.Kc) (hc : c ≠ 0) (hF : FrInv fd) (j : ℕ) :
    DelYEqH Y (fun j La' => VOf Y.Kc fd c j La') (fun j c' L' => tauV Y.Kc fd c j (c', L')) j := by
  intro c' L' _ G hG hO n
  have hF' : ∀ v, IsUnit (fd.frM (j + 1) (c', L') v).det := fun v => hF (j + 1) (c', L') v
  rw [trSub_vOf, thU_polDel (frRel_vOf hF' hc) (wV_det_ne hF' hc) (kV_ne hF' hc) (uV_unit hF' hc) G hG hO, coeff_cD_mapT]
  rfl
end GlobalTheory.FrameB
