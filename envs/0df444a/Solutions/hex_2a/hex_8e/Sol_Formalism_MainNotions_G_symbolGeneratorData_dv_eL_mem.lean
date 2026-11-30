-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.dv_eL_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T10:59:43.646379+00:00
-- url     : https://prove2.me/submissions/e4b13d4c-4fc0-4dc4-8ef4-9ee2973900e4

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_16.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_DvDegOtherMono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r)
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution (j : ℤ) (a : Fin (Mj F j)) : eL F j a ∈ F.letters j := Finset.orderEmbOfFin_mem _ rfl a
end Formalism.MainNotions.G.symbolGeneratorData
