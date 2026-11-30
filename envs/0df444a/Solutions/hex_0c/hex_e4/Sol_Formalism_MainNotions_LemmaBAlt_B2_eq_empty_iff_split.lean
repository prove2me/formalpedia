-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.B2.eq_empty_iff_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:03:31.032992+00:00
-- url     : https://prove2.me/submissions/b236dd93-6df0-4458-87f9-ad8b4e12824d

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_3a.hex_22.Def_Lemmata_GeneralBFactLeftFurther_Imports
import Definitions.hex_b5.hex_06.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_EqEmptyIffSplit
import Theorems.hex_ce.hex_08.Thm_Formalism_MainNotions_LemmaBAlt_B2_card_split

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
open Formalism.MainNotions.LemmaBAlt.B2
variable {σ : Type*} {R : Type*} [CommRing R] {wv : σ → ℕ} {r K : ℕ}
namespace Formalism.MainNotions.LemmaBAlt.B2
theorem _root_.solution (J : Finset (Fin (r + K))) : J = ∅ ↔ Jp J = ∅ ∧ Jt J = ∅ := by
  rw [← Finset.card_eq_zero, ← Finset.card_eq_zero, ← Finset.card_eq_zero, card_split]; omega
end Formalism.MainNotions.LemmaBAlt.B2
