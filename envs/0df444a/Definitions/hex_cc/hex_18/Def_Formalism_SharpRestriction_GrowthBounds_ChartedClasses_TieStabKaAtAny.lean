-- Prove2me | Definitions.hex_cc.hex_18.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_TieStabKaAtAny
-- name    : Formalism_SharpRestriction_GrowthBounds_ChartedClasses_TieStabKaAtAny
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:13:44.841716+00:00
-- url     : https://prove2.me/theorems/cc18d0e0-8323-5863-a0f2-59b252b5dca9
-- title:
--   Tie Stab Ka At Any
-- statement:
--   Definitions and structural lemmas for Tie Stab Ka At Any, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartedClasses/TieStabKaAtAny.lean

import Definitions.hex_75.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ClsChartedLabAt
import Definitions.hex_0b.hex_b4.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SecondKernelStabilizers
import Definitions.hex_44.hex_fc.Def_Formalism_LocalToGlobal_InertKernelTheory_SecondKernelCoupledLastLift
import Theorems.hex_25.hex_ba.Thm_Formalism_L2_G_Model_BC_mem
import Theorems.hex_0c.hex_5b.Thm_Formalism_MainNotions_G_KAat_IsCG_mem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.G.KAat
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.MainNotions.G.CmpJ Formalism.L2.KerInert.SecondKernelInstances
variable {D : D7} {c : LatCmp D} {Tw : TwForms D} {u : D.what₂.Word} {μ : D.what₂.Tup} {w : D.what₂.places.Pl}
  {h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)} {Fl : Fills (D.gat u w h)} {Lv : Levels Fl}
  {I : CmpJIn Tw u μ w h Lv}
def fillEmpty (hE : ∀ j, D.R.m < j → IsEmpty (Lv.comp j)) : ∀ j, D.R.m < j → Lv.comp j → (D.chTw u μ).cls j :=
  fun j hj a => (hE j hj).elim a
end Formalism.MainNotions.G.KAat
end


