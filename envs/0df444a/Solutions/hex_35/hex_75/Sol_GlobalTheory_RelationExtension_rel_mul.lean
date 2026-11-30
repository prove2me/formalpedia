-- Prove2me | solution 1 for GlobalTheory.RelationExtension.rel_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:38:49.470694+00:00
-- url     : https://prove2.me/submissions/24692b32-a49b-4b29-aa02-eba94f393e3e

import Mathlib
import Definitions.hex_62.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RelMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.RelationExtension
variable {A E F : Type} [CommRing A] [CommRing E] [CommRing F]
namespace GlobalTheory.RelationExtension
theorem _root_.solution (ι : A →+* E) (f : A →+* F) (π P : A) {e e' : E} {x x' : F}
    (h : Rel ι f π P e x) (h' : Rel ι f π P e' x') : Rel ι f π P (e * e') (x * x') := by
  obtain ⟨a, m, y, h1, h2⟩ := h
  obtain ⟨a', m', y', h1', h2'⟩ := h'
  refine ⟨a * a', m + m', y * ι a' + ι a * y' + ι P * y * y', ?_, ?_⟩
  · rw [pow_add, map_mul]
    linear_combination (e' * ι π ^ m') * h1 + (ι a + ι P * y) * h1'
  · rw [pow_add, map_mul]
    linear_combination (x' * f π ^ m') * h2 + f a * h2'
end GlobalTheory.RelationExtension
