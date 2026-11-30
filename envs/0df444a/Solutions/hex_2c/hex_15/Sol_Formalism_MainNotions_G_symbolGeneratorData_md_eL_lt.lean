-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.md_eL_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:41:45.943461+00:00
-- url     : https://prove2.me/submissions/20e8dccc-4626-4e3d-b09d-143840f1f40f

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_4c.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_MdWeightMapDomain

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
variable {O : Type} [CommRing O] [IsDomain O] {n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] (F : Frames n' r) (j : ℤ)
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution (a b : Fin (Mj F j)) : eL F j a < eL F j b ↔ a < b := ((F.letters j).orderEmbOfFin rfl).lt_iff_lt
end Formalism.MainNotions.G.symbolGeneratorData
