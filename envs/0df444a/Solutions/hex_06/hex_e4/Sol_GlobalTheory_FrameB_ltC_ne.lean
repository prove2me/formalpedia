-- Prove2me | solution 1 for GlobalTheory.FrameB.ltC_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T08:24:07.863336+00:00
-- url     : https://prove2.me/submissions/3dabf786-40f9-4d72-8e92-0228466405f8

import Mathlib
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc
import Definitions.hex_f6.hex_93.Def_Formalism_LocalToGlobal_InertKernelTheory_SubBSplit
import Definitions.hex_49.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EquivFrameBTheta
import Theorems.hex_50.hex_bb.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Rep_ne_zero
import Theorems.hex_de.hex_ec.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_ne_zero
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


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
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.KerInert.K2 Formalism.L2.KerInert.SecondKernelInstances Formalism.L2.KerInert.SecondKernelDifference Formalism.L2.KerInert.SecondKernelSeries
  Formalism.L2.KerInert.QuadraticBaseChangeGL3 Formalism.L2.KerInert.SecondKernelHermitian
namespace GlobalTheory.FrameB
theorem _root_.solution {p : ℕ} [Fact p.Prime] {g : GL3Theta.G1 p} (hLT : Formalism.L2.G.Pend.LTIso g) : Formalism.L2.PairingIndexBounds.F.ltC g hLT ≠ 0 := by
  unfold Formalism.L2.PairingIndexBounds.F.ltC
  refine inv_ne_zero (mul_ne_zero (Units.ne_zero _) ?_)
  exact ((Units.isUnit _).map (Formalism.L2.G.Pend.wToC p)).ne_zero
end GlobalTheory.FrameB
