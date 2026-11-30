-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.lt_gapCentre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:20:36.731782+00:00
-- url     : https://prove2.me/submissions/b8f5af8a-f15c-468b-a667-21d8ca84e88f

import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_e1.hex_d7.Def_Formalism_FlagUnipotentLattices_ThirdHeightFromSecond
import Definitions.hex_de.hex_94.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_ExistsTowerOfLocalSetting

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.BasicNotions Formalism.BasicNotions.TH
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution {m : ℕ} {g : ℤ} (hg : 2 ≤ g) (b : ℕ → ℤ) (hb : ∀ i, i + 1 < m → g ≤ b (i + 1) - b i) (j : ℕ) :
    b j < gapCentre m g b j := by
  unfold gapCentre
  split_ifs with h
  · have := hb j h
    omega
  · omega
end Formalism.MainNotions.LeviCoordinates
