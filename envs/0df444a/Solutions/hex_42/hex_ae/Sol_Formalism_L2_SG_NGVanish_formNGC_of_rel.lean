-- Prove2me | solution 1 for Formalism.L2.SG.NGVanish.formNGC_of_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T12:55:54.747606+00:00
-- url     : https://prove2.me/submissions/030dec2a-4cc4-4b3c-bc0b-e51ffb35dcf2

import Mathlib
import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Definitions.hex_dd.hex_d4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGVanish

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt
  Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGVanish
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.NGVanish
theorem _root_.solution (h : FormRelC) : FormNGC := by
  intro Cg cb Cw cT CT C0
  obtain ⟨a, b, hh⟩ := h Cg cb Cw cT CT C0
  exact ⟨a, b, fun C' Cl h1 h2 D large₂ X Y u u' hc ν hν t ht hv =>
    hh C' Cl h1 h2 D large₂ X Y u u' hc ν hν t (Set.mem_union_left _ ht) hv⟩
end Formalism.L2.SG.NGVanish
