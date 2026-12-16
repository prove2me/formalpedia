-- Prove2me | solution 1 for Formalism.L2.KerInert.SecondKernelHermitian.chain_linear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:44:15.699579+00:00
-- url     : https://prove2.me/submissions/9fe8e3ff-5a4f-4f7e-b1b4-bef81d0bcaf3

import Definitions.hex_f6.hex_93.Def_Formalism_LocalToGlobal_InertKernelTheory_SubBSplit
import Definitions.hex_13.hex_a5.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_QuadraticBaseChangeGL3
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
import Definitions.hex_1a.hex_3d.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_K2Hermitian
import Theorems.hex_4f.hex_db.Thm_Formalism_L2_KerInert_SecondKernelHermitian_hGd_A
import Theorems.hex_19.hex_26.Thm_Formalism_L2_G_Pend_pr_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.SecondKernelHermitian
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.KerInert.K2 Formalism.L2.KerInert.SecondKernelInstances Formalism.L2.KerInert.SecondKernelDifference Formalism.L2.KerInert.SecondKernelSeries
  Formalism.L2.KerInert.QuadraticBaseChangeGL3
namespace Formalism.L2.KerInert.SecondKernelHermitian
theorem _root_.solution : ChainLin := by
  intro p _ X Kc _ _ j A hA P f
  classical
  exact Formalism.L2.G.Pend.pr_sub A (Formalism.L2.G.Pend.GoodDeg X j) (hGd_A X Kc j A hA) P f
end Formalism.L2.KerInert.SecondKernelHermitian
