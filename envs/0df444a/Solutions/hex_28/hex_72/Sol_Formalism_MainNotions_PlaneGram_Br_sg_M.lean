-- Prove2me | solution 1 for Formalism.MainNotions.PlaneGram.Br.sg_M
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:49:58.861772+00:00
-- url     : https://prove2.me/submissions/48fdc516-7714-4b7a-8af5-7a2e7569a249

import Definitions.hex_01.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrBase
import Definitions.hex_a3.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_AddMemSupportOfMemSupportCoefOut
import Definitions.hex_80.hex_c2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_Monomial
import Definitions.hex_02.hex_7d.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrData

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram
open Formalism.MainNotions.PlaneGram.Br
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r J : ℕ} [NeZero J]
variable (Dt : PlaneGramData.SignedChainData p O r J)
namespace Formalism.MainNotions.PlaneGram.Br
theorem _root_.solution (x : PlaneGramData.ML J Dt.nL r) : Dt.modelLet.vec x = (toData Dt).msg (fM Dt x) := by
  cases x <;> rfl
end Formalism.MainNotions.PlaneGram.Br
