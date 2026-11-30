-- Prove2me | solution 1 for Formalism.MainNotions.WachCoordinates.Br.ePar_sh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:02:49.935178+00:00
-- url     : https://prove2.me/submissions/a3322edf-6920-476c-891d-24c2a0844a0b

import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_07.hex_40.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcParametersShiftInvariant
import Theorems.hex_64.hex_91.Thm_Formalism_MainNotions_WachCoordinates_Br_ellMax_sh
import Theorems.hex_88.hex_c9.Thm_Formalism_MainNotions_WachCoordinates_Br_rrPar_sh
import Theorems.hex_a1.hex_bc.Thm_Formalism_MainNotions_WachCoordinates_Br_arc_parameters_shift_invariant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
variable {n : ℕ} (a : ZMod n)
variable [NeZero n]
namespace Formalism.MainNotions.WachCoordinates.Br
theorem _root_.solution (l j g h : ℕ) (H₁ H₂ : ZMod n → ℕ) (cuts : Finset (ZMod n)) (arcLen : ZMod n → ℕ) :
    ePar l n j g h (sh a H₁) (sh a H₂) (shC a cuts) (sh a arcLen) =
      ePar l n j g h H₁ H₂ cuts arcLen := by
  unfold ePar
  rw [rrPar_sh, arc_parameters_shift_invariant, ellMax_sh]
end Formalism.MainNotions.WachCoordinates.Br
