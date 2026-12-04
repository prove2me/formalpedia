-- Prove2me | solution 1 for GlobalTheory.T.absIrrDistinct_of_isSS_absIrr_mapRep_nonIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:38:10.010669+00:00
-- url     : https://prove2.me/submissions/f9ae8bcb-6db0-4524-a0dd-a8f54b29ee1a

import Mathlib
import Definitions.hex_6f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsIrrDistinctOfSsOfAbsIrrOfMapRepDistinct
import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_a6.hex_77.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsIrrDistinctOfSsOfAbsIrrOfMapRepDistinctStatement
import Theorems.hex_28.hex_40.Thm_GlobalTheory_absIrrDistinct_of_ss_of_absIrr_of_mapRep_distinct


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {k Γ : Type} [Field k] [Group Γ] {L : Type} [Field L] (f : k →+* L) {a : ℕ} (ρ : Γ →* GL (Fin a) k), IsSSRep ρ → (∀ W, IsIrrSub ρ W → AbsIrrSub ρ W) → (∀ W₁ W₂, IsIrrSub (mapRep f ρ) W₁ → IsIrrSub (mapRep f ρ) W₂ → W₁ ⊓ W₂ = ⊥ → ¬ IsoSub (mapRep f ρ) W₁ W₂) → AbsIrrDistinct (matRep ((Units.coeHom _).comp ρ)) := by
  first | exact @GlobalTheory.absIrrDistinct_of_ss_of_absIrr_of_mapRep_distinct | exact GlobalTheory.absIrrDistinct_of_ss_of_absIrr_of_mapRep_distinct | (intros; apply GlobalTheory.absIrrDistinct_of_ss_of_absIrr_of_mapRep_distinct <;> assumption)
end _root_.GlobalTheory.T
