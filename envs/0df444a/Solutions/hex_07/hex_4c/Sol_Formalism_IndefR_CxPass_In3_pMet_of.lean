-- Prove2me | solution 1 for Formalism.IndefR.CxPass.In3.pMet_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T19:49:25.602477+00:00
-- url     : https://prove2.me/submissions/110d0a86-9684-408c-88e2-7ec5fe39126c

import Mathlib
import Definitions.hex_9f.hex_79.Def_Formalism_LocalToGlobal_IndefiniteReal_InBlock
import Definitions.hex_ae.hex_e3.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassMet
import Definitions.hex_11.hex_9a.Def_Formalism_LocalToGlobal_Divisibility_TrivialExtensionSideWellFormed
import Definitions.hex_f4.hex_5e.Def_Formalism_LocalToGlobal_IndefiniteReal_MajorantAtBaseEqInnerOfPackage
import Theorems.hex_fd.hex_3c.Thm_Formalism_IndefR_CxPass_In3_pMet_core
import Theorems.hex_51.hex_29.Thm_Formalism_IndefR_CxPass_BlockMetrics_majAt_scaleFrame
import Theorems.hex_58.hex_60.Thm_Formalism_IndefR_CxPass_In_pMet_core
import Theorems.hex_fa.hex_20.Thm_Formalism_IndefR_CxPass_In_transferS_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.L2.GlobalTheoryTheory.DivPassage
open Formalism.IndefR.CxPass.In
open Formalism.IndefR.CxPass.In3
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}
  (I : In3 K G Pl0 I0 Ty T m)
namespace Formalism.IndefR.CxPass.In3
theorem _root_.solution (hJt : I.PJt) (hJ : I.PJ) : I.PMet :=
  I.pMet_core transferS_holds (fun X c hc v x y => BlockMetrics.majAt_scaleFrame X c hc v x y) hJt hJ
end Formalism.IndefR.CxPass.In3
