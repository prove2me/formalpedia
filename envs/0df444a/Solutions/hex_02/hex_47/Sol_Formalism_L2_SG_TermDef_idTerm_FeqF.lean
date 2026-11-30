-- Prove2me | solution 1 for Formalism.L2.SG.TermDef.idTerm_FeqF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:55:24.87594+00:00
-- url     : https://prove2.me/submissions/800e7adb-8755-4063-9fc6-58b508a2ee6f

import Mathlib
import Definitions.hex_de.hex_6a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FlagEEqHyperbolic
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Theorems.hex_0c.hex_c5.Thm_Formalism_L2_SG_TermDef_one_mem_NLam
import Theorems.hex_68.hex_90.Thm_Formalism_L2_SG_TermDef_rep_mk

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermDef
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D}
variable (D)
variable {D}
namespace Formalism.L2.SG.TermDef
theorem _root_.solution {u : D.what₂.Word} (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E))
    (what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)) (hrows : IsRowReps D F0 what₂)
    (Λ : Submodule (𝓞 D.host.E) (VS D).V) (hΛ : Λ ∈ what₂) : (idTerm F0 what₂ hrows Λ hΛ).FeqF := by
  unfold Term.FeqF IsFeqF
  exact ⟨lf D F0, rep_mk _, 1, one_mem_NLam _ _, fun _ => rfl⟩
end Formalism.L2.SG.TermDef
