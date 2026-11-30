-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.sub_ge_of_spaced_seq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:20:46.025786+00:00
-- url     : https://prove2.me/submissions/63e3da35-8692-4193-9ce6-e6d918391f05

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
theorem _root_.solution {m : ℕ} {g : ℤ} (hg : 0 ≤ g) (b : ℕ → ℤ) (hb : ∀ i, i + 1 < m → g ≤ b (i + 1) - b i) :
    ∀ i j, i < j → j < m → g ≤ b j - b i := by
  intro i j hij hjm
  induction j with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h | h
    · have e1 := ih h (by omega)
      have e2 := hb n (by omega)
      linarith
    · subst h
      exact hb _ (by omega)
end Formalism.MainNotions.LeviCoordinates
