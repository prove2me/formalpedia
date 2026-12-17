-- Prove2me | solution 1 for GlobalTheory.TwV.DelA.applyFrame_and_entQFrame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T23:28:48.418583+00:00
-- url     : https://prove2.me/submissions/5cb36a37-428d-4a15-95d5-0f21cf6328df

import Definitions.hex_d7.hex_05.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RkLe
import Definitions.hex_05.hex_29.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OperatorOnFrameAndClassSummandPolynomial
import Theorems.hex_b2.hex_4f.Thm_GlobalTheory_TwV_DelA_applyFrame
import Theorems.hex_51.hex_b9.Thm_GlobalTheory_TwV_DelA_entQFrame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert Formalism.UG Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelProjection Formalism.L2.KerInert.QuadraticBaseChangeGL3 Formalism.L2.KerInert.SecondKernelDifference Formalism.L2.KerInert.SecondKernelHermitian GlobalTheory.TwV.DelA
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.DelA
open MvPolynomial
namespace GlobalTheory.TwV.DelA
theorem _root_.solution : Formalism.L2.KerInert.SecondKernelDifference.ApplyFrame ∧ Formalism.L2.KerInert.SecondKernelDifference.EntQFrame :=
  ⟨applyFrame, entQFrame⟩
end GlobalTheory.TwV.DelA
