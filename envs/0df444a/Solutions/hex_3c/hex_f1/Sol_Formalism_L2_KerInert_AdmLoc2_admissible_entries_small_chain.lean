-- Prove2me | solution 1 for Formalism.L2.KerInert.AdmLoc2.admissible_entries_small_chain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T11:43:55.047427+00:00
-- url     : https://prove2.me/submissions/11e6686e-114f-45dd-aa4a-fc0b68ec4ca6

import Definitions.hex_49.hex_24.Def_Formalism_LocalToGlobal_InertKernelTheory_ThetaSeriesDataHypothesesBelowMaximalLevel
import Definitions.hex_38.hex_e0.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SecondKernelCoupled
import Definitions.hex_27.hex_dd.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_LatticeShapeMiddleHolds
import Definitions.hex_9f.hex_cb.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FirstKernelSmallOfFrameTwist
import Definitions.hex_e0.hex_9b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AdmissibleEntriesOfKernelLaw
import Theorems.hex_25.hex_15.Thm_Formalism_L2_KerInert_AdmLoc2_admissible_entries_of_kernel_law
import Theorems.hex_cb.hex_9c.Thm_Formalism_L2_KerInert_KGLt_first_kernel_law_global_small


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.AdmLoc2
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.PairingIndexBounds.F
open Formalism.L2.KerInert.AdmLoc (pendG CurveIn XiIn)
variable [Fact _root_.Formalism.L2.Th1.CM.CM2]
namespace Formalism.L2.KerInert.AdmLoc2
theorem _root_.solution : AdmAtEnt2 := admissible_entries_of_kernel_law Formalism.L2.KerInert.KGLt.first_kernel_law_global_small
end Formalism.L2.KerInert.AdmLoc2
