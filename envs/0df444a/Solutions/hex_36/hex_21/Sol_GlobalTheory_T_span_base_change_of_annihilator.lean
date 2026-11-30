-- Prove2me | solution 1 for GlobalTheory.T.span_base_change_of_annihilator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:20:50.177469+00:00
-- url     : https://prove2.me/submissions/8cfeb571-5728-47ec-953e-6049a874547e

import Mathlib
import Definitions.hex_d1.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanBaseChangeOfAnnihilator
import Mathlib
import Definitions.hex_fc.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanBaseChangeOfAnnihilatorStatement
import Theorems.hex_21.hex_54.Thm_GlobalTheory_mem_span_image_of_orthogonal_rational_annihilator


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F R : Type) [Field F] [CommRing R] [Algebra F R] (κ : Type) [Fintype κ] (A : Set (κ → F)) (x : κ → R),
    (∀ y : κ → F, (∀ a ∈ A, a ⬝ᵥ y = 0) → x ⬝ᵥ (fun i => algebraMap F R (y i)) = 0) →
    x ∈ Submodule.span R ((fun a : κ → F => fun i => algebraMap F R (a i)) '' A) := by
  first | exact @GlobalTheory.mem_span_image_of_orthogonal_rational_annihilator | exact GlobalTheory.mem_span_image_of_orthogonal_rational_annihilator | (intros; apply GlobalTheory.mem_span_image_of_orthogonal_rational_annihilator <;> assumption)
end _root_.GlobalTheory.T
