-- Prove2me | solution 1 for Formalism.ExponentWindows.E.phi_free_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:44:41.672441+00:00
-- url     : https://prove2.me/submissions/3b97564f-c506-4e9b-b3d4-34f16f3c5543

import Mathlib
import Definitions.hex_1e.hex_fe.Def_Formalism_DistinguishedUnitIdeals_PhiFreeOfBasis
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_97.hex_b6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEPrim
import Definitions.hex_87.hex_fb.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Descent
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_6e.hex_68.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_PolynomialEvaluationValuation
import Theorems.hex_9b.hex_27.Thm_Formalism_ExponentWindows_E_PolynomialValuationLemmas_phiFree_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open PolynomialValuationLemmas
namespace Formalism.ExponentWindows.E
theorem _root_.solution : PhiFreeOf := by
  intro O _ B n V₀ _ _ L₀ e₀ i k hB hU
  exact phiFree_of L₀ e₀ hU i k hB
end Formalism.ExponentWindows.E
