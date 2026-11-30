-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.dv_mem_letters
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T10:59:45.544781+00:00
-- url     : https://prove2.me/submissions/8006ea75-091b-42fa-a049-200dd0ae312e

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_16.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_DvDegOtherMono
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc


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
variable {F} {L₁ N₁ : ℕ}
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution (j y : ℤ) : y ∈ F.letters j ↔ (F.fr (j - 1) 0 ≤ y ∧ y ≤ F.fr j (r - 1)) ∧ posOf n' y ∈ F.TT := by
  unfold Frames.letters
  rw [Finset.mem_filter, Finset.mem_Icc]
end Formalism.MainNotions.G.symbolGeneratorData
