-- Prove2me | solution 1 for Formalism.MainNotions.Pk.kernel_ratio_closed_of_class
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:37:03.362977+00:00
-- url     : https://prove2.me/submissions/cd7408a8-f998-4909-bb69-05738bd73c68

import Definitions.hex_46.hex_f5.Def_Formalism_SharpRestriction_SmoothDesignExistence_WithSmOfWithCh
import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_70.hex_89.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_KernelRatioClosedWithCharacters
import Theorems.hex_10.hex_c7.Thm_Formalism_MainNotions_Pk_Closed_of_class
import Theorems.hex_05.hex_79.Thm_Formalism_MainNotions_Pk_kRatE_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.Pk
open Formalism.BasicNotions
namespace Formalism.MainNotions.Pk
theorem _root_.solution {𝒞 : FamClass} (h : ∀ {eps : ℝ} (Fm : FamP eps), 𝒞 Fm → LLKerE Fm) :
    Closed 𝒞 fun Fm _ => flipTwoThree.admF7 Fm :=
  Closed.of_class (P := fun Fm _ => flipTwoThree.admF7 Fm) fun Fm _ hc => kRatE_of (h Fm hc)
end Formalism.MainNotions.Pk
