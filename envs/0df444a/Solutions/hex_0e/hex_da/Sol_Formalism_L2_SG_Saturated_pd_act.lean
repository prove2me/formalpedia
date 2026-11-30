-- Prove2me | solution 1 for Formalism.L2.SG.Saturated.pd_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:00:42.399637+00:00
-- url     : https://prove2.me/submissions/2f3c01fb-1fc5-448c-9f2f-a6431544dec4

import Mathlib
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Theorems.hex_54.hex_2c.Thm_Formalism_L2_SG_Saturated_mapL_eq_self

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Saturated
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D} {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
namespace Formalism.L2.SG.Saturated
theorem _root_.solution (hPD : PDIso D) {Λ : Submodule (𝓞 D.host.E) (VS D).V} (β : AutF Λ (lf D F0))
    {F' : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)} (h : PD D Λ (lf D F0) u' F') :
    PD D Λ (lf D F0) u' (act β F') := by
  have e := hPD u' β.1 (AutF.isom β) Λ (lf D F0) F'
  rw [AutF.lam β, mapL_eq_self β.1 (AutF.isom β) _ (mem_AutF.mp β.2).2.1 (mem_AutF.mp β.2).2.2] at e
  exact e.mpr h
end Formalism.L2.SG.Saturated
