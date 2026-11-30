-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.letter_weight_strictAnti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:07:27.090698+00:00
-- url     : https://prove2.me/submissions/b0043457-9c8a-4fca-b0d6-537d5c4c6673

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_b0.hex_fa.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_LetterWeightPos
import Theorems.hex_fe.hex_8f.Thm_Formalism_MainNotions_G_symbolGeneratorData_letter_enum_upper_bound
import Theorems.hex_82.hex_13.Thm_Formalism_MainNotions_G_symbolGeneratorData_letter_enum_strictMono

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
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r) (j : ℤ) (p : ℕ)
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution (hp : 1 < p) : StrictAnti (omL F j p) := by
  intro a b hab
  unfold omL
  apply Nat.pow_lt_pow_right hp
  have h1 := letter_enum_strictMono F j hab
  have h2 := letter_enum_upper_bound F j b
  omega
end Formalism.MainNotions.G.symbolGeneratorData
