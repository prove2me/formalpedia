-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LsNc5.coordMeas_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:34:25.46315+00:00
-- url     : https://prove2.me/submissions/d1583183-740d-4ca8-8ccf-ab0d36ca3f18

import Mathlib
import Definitions.hex_0d.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_CovolNOfSteps
import Definitions.hex_fa.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MMatEntryMeasurable
import Theorems.hex_c9.hex_e4.Thm_Formalism_L2_SG_Pf_LsNc5_kap_measurable
import Theorems.hex_a5.hex_bf.Thm_Formalism_L2_SG_Pf_LsNc5_ninfU_closed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped ENNReal
open Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LsNc5
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.Pf.LsNc5
theorem _root_.solution (h : KapInj) : CoordMeas := by
  intro D X u
  exact ⟨kap_measurable X u, (ninfU_closed X u).measurableSet, h D X u⟩
end Formalism.L2.SG.Pf.LsNc5
