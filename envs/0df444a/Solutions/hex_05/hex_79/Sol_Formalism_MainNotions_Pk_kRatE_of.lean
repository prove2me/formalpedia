-- Prove2me | solution 1 for Formalism.MainNotions.Pk.kRatE_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:04:11.773171+00:00
-- url     : https://prove2.me/submissions/f944428e-13c9-4e2b-918b-fc6fcac79235

import Definitions.hex_8d.hex_44.Def_Formalism_SharpRestriction_DesignExistsOfChoices
import Definitions.hex_8a.hex_54.Def_Formalism_SharpRestriction_GlobalSchurBounds_AlgebraicJets
import Definitions.hex_99.hex_c7.Def_Formalism_SharpRestriction_Divisibility_PrinLevClass
import Definitions.hex_e0.hex_dd.Def_Formalism_SharpRestriction_LevelLetterCocycles_AlignN
import Definitions.hex_fa.hex_c9.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DGamMink
import Definitions.hex_7a.hex_57.Def_Formalism_SharpRestriction_SmoothDesignExistence_DesignExistsDes
import Definitions.hex_46.hex_f5.Def_Formalism_SharpRestriction_SmoothDesignExistence_WithSmOfWithCh
import Theorems.hex_6a.hex_e4.Thm_Formalism_MainNotions_AlgebraicJets_llKer_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pk
open Formalism.BasicNotions
namespace Formalism.MainNotions.Pk
theorem _root_.solution {eps : ℝ} {Fm : FamP eps} (h : LLKerE Fm) :
    ∃ x0 : ℝ, ∀ x ≥ x0, Fm.x1 < x → ∀ i : Fm.Ix x, StandardLatticesGL3.kRat (Fm.D x i) := by
  obtain ⟨x0, h⟩ := h
  exact ⟨x0, fun x hx h1 i => ((AlgebraicJets.llKer_iff _ _).1 (h x hx h1 i)).1⟩
end Formalism.MainNotions.Pk
