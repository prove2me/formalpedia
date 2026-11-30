-- Prove2me | solution 1 for GlobalTheory.exists_span_eq_pow_card_classGroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:06:25.171478+00:00
-- url     : https://prove2.me/submissions/f2a9bbeb-cb88-4ef8-8a22-3efb7e202991

import Mathlib
import Definitions.hex_0d.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrescribedValuationDifferenceElements

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain WithZero
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {A : Type} [CommRing A] [IsDedekindDomain A]
    [Finite (ClassGroup A)] (P : Ideal A) (hP : P ≠ ⊥) :
    ∃ x : A, P ^ Nat.card (ClassGroup A) = Ideal.span {x} := by
  have hm : P ∈ nonZeroDivisors (Ideal A) := mem_nonZeroDivisors_of_ne_zero hP
  have hm' : P ^ Nat.card (ClassGroup A) ∈ nonZeroDivisors (Ideal A) := pow_mem hm _
  have h1 : ClassGroup.mk0 (⟨_, hm'⟩ : nonZeroDivisors (Ideal A)) = 1 := by
    have : (⟨_, hm'⟩ : nonZeroDivisors (Ideal A)) =
        (⟨P, hm⟩ : nonZeroDivisors (Ideal A)) ^ Nat.card (ClassGroup A) := Subtype.ext rfl
    rw [this, map_pow]; exact pow_card_eq_one'
  obtain ⟨x, hx⟩ := ((ClassGroup.mk0_eq_one_iff hm').1 h1).principal
  exact ⟨x, hx⟩
end GlobalTheory
