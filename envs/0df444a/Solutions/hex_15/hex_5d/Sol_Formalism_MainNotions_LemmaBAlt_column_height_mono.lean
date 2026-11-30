-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.column_height_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T06:56:10.810053+00:00
-- url     : https://prove2.me/submissions/f9c8a9f1-acf1-4374-b45e-afe0bef2c38f

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {R : Type*} [CommRing R] {N n : ℕ} (LL : Letters (Fin N))
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution {nu mu : Fin n → ℤ} (h : ∀ a, nu a ≤ mu a) (c : ℤ) : colH nu c ≤ colH mu c := by
  unfold colH
  refine Finset.card_le_card fun m hm => ?_
  rw [Finset.mem_filter] at hm ⊢
  exact ⟨hm.1, hm.2.trans (h m)⟩
end Formalism.MainNotions.LemmaBAlt
