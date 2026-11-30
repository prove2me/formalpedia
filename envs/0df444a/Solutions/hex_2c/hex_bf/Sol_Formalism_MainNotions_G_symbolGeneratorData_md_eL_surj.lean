-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.md_eL_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:43:10.221281+00:00
-- url     : https://prove2.me/submissions/3a0625a4-fb8a-4698-bc30-2cfbdb3486df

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
theorem _root_.solution {x : ℤ} (hx : x ∈ F.letters j) : ∃ i, eL F j i = x := by
  have h := Finset.range_orderEmbOfFin (F.letters j) rfl
  have hx' : x ∈ Set.range ((F.letters j).orderEmbOfFin rfl) := by rw [h]; exact hx
  exact hx'
end Formalism.MainNotions.G.symbolGeneratorData
