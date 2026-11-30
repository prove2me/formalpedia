-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.ge_N_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:59:33.714872+00:00
-- url     : https://prove2.me/submissions/f35b121e-4b6e-406a-be29-fa6692c8a3c3

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_27.hex_41.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeOldest
import Theorems.hex_b6.hex_ff.Thm_Formalism_MainNotions_G_symbolGeneratorData_ge_N_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r)
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution {x y1 y2 : ℤ} (h1 : y1 < x) (h2 : y2 < x) (hT1 : posOf n' y1 ∈ F.TT) (hE1 : Even y1)
    (hT2 : posOf n' y2 ∈ F.TT) (hE2 : Even y2) (h : geN F x y1 = geN F x y2) : y1 = y2 := by
  rcases lt_trichotomy y1 y2 with h' | h' | h'
  · have := ge_N_lt F h' h2 hT2 hE2; omega
  · exact h'
  · have := ge_N_lt F h' h1 hT1 hE1; omega
end Formalism.MainNotions.G.symbolGeneratorData
