-- Prove2me | solution 1 for GlobalTheory.leadMinorE_zhatL_dcrel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:09:39.815143+00:00
-- url     : https://prove2.me/submissions/f8645206-398a-4d3a-a30d-cee7d04d09fe

import Mathlib
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_48.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TermDefPf
import Definitions.hex_3c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeadMinorGramMatrixConstDoubleCoset
import Theorems.hex_7e.hex_c9.Thm_Formalism_L2_SG_Pf_leadMinor_uni
import Theorems.hex_f5.hex_8e.Thm_Formalism_L2_SG_Pf_zhat_rel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ (D : D7) (Λ : Submodule (NumberField.RingOfIntegers D.host.E) (VS D).V) (T T' : D.host.E)
      (F : LFlag (VS D) D.R.rS T) (F₁ F₂ : LFlag (VS D) D.R.rS T'),
      Formalism.L2.SG.TermDef.DCRel Λ F F₁ F₂ → ∀ l : ℕ, leadMinorE (ZhatL F F₂) l = leadMinorE (ZhatL F F₁) l := by
  intro D Λ T T' F F₁ F₂ h l
  obtain ⟨A, B, hA0, hA1, hB0, hB1, hZ⟩ := Formalism.L2.SG.Pf.zhat_rel F h
  rw [hZ]
  exact Formalism.L2.SG.Pf.leadMinor_uni A _ B hA0 hA1 hB0 hB1 l
end GlobalTheory
