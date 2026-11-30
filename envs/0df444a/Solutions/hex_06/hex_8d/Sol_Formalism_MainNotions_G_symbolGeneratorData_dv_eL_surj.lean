-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.dv_eL_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:44:23.670112+00:00
-- url     : https://prove2.me/submissions/c8617e01-f0bf-42b8-b5e5-213f788e022a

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
theorem _root_.solution (j : ℤ) (x : ℤ) (hx : x ∈ F.letters j) : ∃ a, eL F j a = x := by
  have h := Finset.range_orderEmbOfFin (F.letters j) rfl
  have hx' : x ∈ Set.range ((F.letters j).orderEmbOfFin rfl) := by rw [h]; exact Finset.mem_coe.2 hx
  exact hx'
end Formalism.MainNotions.G.symbolGeneratorData
