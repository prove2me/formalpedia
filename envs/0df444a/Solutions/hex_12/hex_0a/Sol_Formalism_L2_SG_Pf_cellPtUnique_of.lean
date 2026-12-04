-- Prove2me | solution 1 for Formalism.L2.SG.Pf.cellPtUnique_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:30:03.014377+00:00
-- url     : https://prove2.me/submissions/c695c5dc-ed67-429e-82f6-d3b9ef05ac72

import Mathlib
import Definitions.hex_96.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_PairVal
import Definitions.hex_3b.hex_6c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellBru
import Definitions.hex_eb.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PairValPf
import Theorems.hex_5e.hex_09.Thm_Formalism_L2_SG_Pf_pt_eq_of_cells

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
namespace Formalism.L2.SG.Pf
theorem _root_.solution (hCP : CellPointUniq) (hTF : TermFun D u u') (hrows : IsRowReps D F0 what₂) :
    CellPtUnique D u u' F0 what₂ := by
  intro t w w' hw hw'
  obtain ⟨F₁, hR₁, -, hc₁⟩ := hw
  obtain ⟨F₂, hR₂, -, hc₂⟩ := hw'
  exact pt_eq_of_cells hCP hTF hrows t hR₁ hR₂ hc₁ hc₂
end Formalism.L2.SG.Pf
