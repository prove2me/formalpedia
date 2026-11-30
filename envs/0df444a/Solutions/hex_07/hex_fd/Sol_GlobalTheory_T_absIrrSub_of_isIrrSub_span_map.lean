-- Prove2me | solution 1 for GlobalTheory.T.absIrrSub_of_isIrrSub_span_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:34:27.686132+00:00
-- url     : https://prove2.me/submissions/508ff684-e199-4314-b1f3-0d774ce2323c

import Mathlib
import Definitions.hex_5f.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbsIrrSubOfIsIrrSubMap
import Mathlib
import Definitions.hex_b8.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SplitRep
import Definitions.hex_f9.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbsIrrSubOfIsIrrSubMapStatement
import Theorems.hex_c2.hex_6a.Thm_GlobalTheory_AbsIrrOfAlgClosed_absIrrSub_of_isIrrSub_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.ConjugateSelfDual Formalism.MainNotions.N Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {k Γ L : Type} [Field k] [Group Γ] [Field L] [IsAlgClosed L] (f : k →+* L) {a : ℕ} (ρ : Γ →* GL (Fin a) k) (W : Submodule k (Fin a → k)), IsInv ρ W → IsIrrSub (mapRep f ρ) (Submodule.span L ((fun v => f ∘ v) '' (W : Set (Fin a → k)))) → AbsIrrSub ρ W := by
  first | exact @GlobalTheory.AbsIrrOfAlgClosed.absIrrSub_of_isIrrSub_map | exact GlobalTheory.AbsIrrOfAlgClosed.absIrrSub_of_isIrrSub_map | (intros; apply GlobalTheory.AbsIrrOfAlgClosed.absIrrSub_of_isIrrSub_map <;> assumption)
end _root_.GlobalTheory.T
