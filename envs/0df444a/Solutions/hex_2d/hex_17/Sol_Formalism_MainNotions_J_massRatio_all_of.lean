-- Prove2me | solution 1 for Formalism.MainNotions.J.massRatio_all_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:45:01.336134+00:00
-- url     : https://prove2.me/submissions/473ac990-4bd1-49fd-a802-de0219479b0f

import Mathlib
import Definitions.hex_62.hex_e9.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLa
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_7d.hex_13.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLb
import Theorems.hex_76.hex_fb.Thm_Formalism_MainNotions_J_std_ortho
import Theorems.hex_1e.hex_11.Thm_Formalism_MainNotions_J_mass_ortho_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open NumberField Formalism.HermitianLatticesTheory Formalism.BasicNotions
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.J
theorem _root_.solution (h : StandardLattice.SiegelMassRatioCM) : SiegelMassRatio := by
  intro K _ _ _ hK M hM V V' _ _ _ _ _ _ _ _ hV hV' L L' _ _ hL hL'
  rw [mass_ortho_eq hL (std_ortho K M), mass_ortho_eq hL' (std_ortho K (M - 1))]
  exact h K hK M hM
end Formalism.MainNotions.J
