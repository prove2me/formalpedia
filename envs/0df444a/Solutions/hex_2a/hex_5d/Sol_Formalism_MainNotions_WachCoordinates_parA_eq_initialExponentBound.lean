-- Prove2me | solution 1 for Formalism.MainNotions.WachCoordinates.parA_eq_initialExponentBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:42:49.314883+00:00
-- url     : https://prove2.me/submissions/f1df808f-ef27-4824-ad34-8b7227576a6d

import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_a3.hex_45.Def_Formalism_DistinguishedUnitIdeals_FinalArcProps
import Definitions.hex_a4.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExponentWindowSubsetShort

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates
open Formalism.ExponentWindows (Kind)
namespace Formalism.MainNotions.WachCoordinates
theorem _root_.solution (l n : ℕ) [NeZero n] (j g h : ℕ) (H₁ H₂ : ZMod n → ℕ)
    (cuts : Finset (ZMod n)) (arcLen : ZMod n → ℕ) :
    Formalism.ExponentWindows.E.parA (sigPar l g h j) (rrPar l n H₁ H₂ cuts) g (ellMax cuts arcLen) =
      initialExponentBound l n j g h H₁ H₂ cuts arcLen := rfl
end Formalism.MainNotions.WachCoordinates
