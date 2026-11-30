-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.tfFacts_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:59:44.341586+00:00
-- url     : https://prove2.me/submissions/5818311d-b5db-4f6f-a80f-9351409bc33e

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_eb.hex_f6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CriticalLevelLowOfRefined

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Cnt Formalism.MainNotions.S.UnitaryVolumeMass Formalism.MainNotions.S.Bridge
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {D : D7} {large₂ : SizeData₂ D} {C' Cl Cg cb Cu cT CT C0 : ℝ}
    (h : Hyp0 D large₂ C' Cl Cg cb Cu cT CT C0) : TfFacts D large₂ C' Cl Cu C0 := by
  obtain ⟨hH, hD, hC0⟩ := h
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23,
    a24, a25⟩ := hH
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14⟩ := hD
  exact
    { hGam := a1, hk := a2, hfk := a4, hb1 := a8, hg0 := a12, hg1 := a14
      hbk := fun τ j h1 h2 => le_trans (le_max_left _ _) (a16 τ j h1 h2).1
      hu1 := a18, hv := a19, hDel := a20, hCl0 := a25
      dv := fun τ l h1 h2 => (d1 τ l h1 h2).1
      du := d3, dn := d4, dt := d6, dw := fun u => (d10 u).1, hC0 := hC0 }
end Formalism.MainNotions.BridgeLemma
