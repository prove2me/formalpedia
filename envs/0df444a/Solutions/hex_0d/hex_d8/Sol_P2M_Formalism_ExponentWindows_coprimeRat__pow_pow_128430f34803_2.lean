-- Prove2me | solution 2 for P2M_Formalism_ExponentWindows_coprimeRat__pow_pow_128430f34803
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:31:32.628771+00:00
-- url     : https://prove2.me/submissions/377ebb9a-1656-428b-adc5-24426beedeee

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_b6.hex_3f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LinExtEqZeroOfMemExt
import Theorems.hex_61.hex_a6.Thm_P2M_Formalism_ExponentWindows_coprimeRat__symm_ce4c80e67855
import Theorems.hex_c1.hex_9d.Thm_P2M_Formalism_ExponentWindows_coprimeRat__pow_right_d453135298b0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
open PowerSeries
variable {O : Type} [CommRing O] [IsDomain O]
namespace Formalism.ExponentWindows
theorem _root_.solution (ϖ : O) (P Q : PowerSeries O) (h : CoprimeRat ϖ P Q) (m n : ℕ) :
    CoprimeRat ϖ (P ^ m) (Q ^ n) :=
  coprimeRat₂_symm ϖ _ _ (coprimeRat₂_pow_right ϖ _ _
    (coprimeRat₂_symm ϖ _ _ (coprimeRat₂_pow_right ϖ P Q h n)) m)
end Formalism.ExponentWindows
