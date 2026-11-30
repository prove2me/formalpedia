-- Prove2me | solution 1 for Formalism.MainNotions.PlaneGram.Br.sg_O
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:54:50.569635+00:00
-- url     : https://prove2.me/submissions/3f8135c2-d87e-4f54-b1a0-d77de674c486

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
theorem _root_.solution (x : PlaneGramData.TL J Dt.nL r) : Dt.trueLet.vec x = (toData Dt).osg (gO Dt x) := by
  rcases x with ⟨j, l | m⟩ <;> rfl
end Formalism.MainNotions.PlaneGram.Br
