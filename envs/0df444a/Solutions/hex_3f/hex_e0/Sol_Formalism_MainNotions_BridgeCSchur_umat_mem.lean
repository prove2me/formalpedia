-- Prove2me | solution 1 for Formalism.MainNotions.BridgeCSchur.umat_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T04:42:09.613073+00:00
-- url     : https://prove2.me/submissions/456704ff-fd52-44ec-97c6-f90f61b16f9b

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCSchur
open Formalism.MainNotions.S
variable {n : ℕ} {ε : Fin n → Bool}
namespace Formalism.MainNotions.BridgeCSchur
theorem _root_.solution (g : Formalism.REAL.UJ ε) : umat g ∈ UJset ε := by
  first
  | exact g.2
  | exact g.prop
end Formalism.MainNotions.BridgeCSchur
