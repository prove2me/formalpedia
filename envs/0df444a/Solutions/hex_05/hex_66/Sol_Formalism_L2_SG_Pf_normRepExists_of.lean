-- Prove2me | solution 1 for Formalism.L2.SG.Pf.normRepExists_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:15:20.485883+00:00
-- url     : https://prove2.me/submissions/d1d02773-509f-4178-8249-48015f38e573

import Mathlib
import Definitions.hex_96.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_PairVal
import Definitions.hex_3b.hex_6c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellBru
import Definitions.hex_eb.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PairValPf
import Theorems.hex_f6.hex_c0.Thm_Formalism_L2_SG_Pf_cell_rep_iff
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
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
namespace Formalism.L2.SG.Pf
theorem _root_.solution (hN : NormRepStep D u u') (hTF : TermFun D u u') (hrows : IsRowReps D F0 what₂) :
    NormRepExists D u u' F0 what₂ := by
  intro t w hw hrel hgen
  have hΛ := hrows.1 _ t.mem
  obtain ⟨F', hR', hA⟩ := hN F0 t.lam hΛ t.cls hrel hgen
  obtain ⟨F₁, hR₁, -, hc₁⟩ := hw
  obtain ⟨L, U, hL, hU, e⟩ := (cell_rep_iff (hTF F0 t.lam hΛ).2.1 hR₁ hR' w).mp hc₁
  exact ⟨(F', L, U), hR', hA, hL, hU, e⟩
end Formalism.L2.SG.Pf
