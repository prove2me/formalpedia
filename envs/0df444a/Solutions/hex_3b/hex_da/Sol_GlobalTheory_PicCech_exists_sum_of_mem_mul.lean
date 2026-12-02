-- Prove2me | solution 1 for GlobalTheory.PicCech.exists_sum_of_mem_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:25:38.041365+00:00
-- url     : https://prove2.me/submissions/a618468b-60fb-492a-a49a-004c212153e2

import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_f8.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitDescentCocycleDescendedSubmoduleEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.PicCech
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
namespace GlobalTheory.PicCech
theorem _root_.solution {M N : Submodule A B} {z : B} (hz : z ∈ M * N) :
    ∃ (ι : Type) (_ : Fintype ι) (x y : ι → B), (∀ i, x i ∈ M) ∧ (∀ i, y i ∈ N) ∧ ∑ i, x i * y i = z := by
  induction hz using Submodule.mul_induction_on' with
  | mem_mul_mem m hm n hn => exact ⟨Unit, inferInstance, fun _ => m, fun _ => n, fun _ => hm, fun _ => hn, by simp⟩
  | add a _ b _ ha hb =>
    obtain ⟨ι, _, x, y, hx, hy, hs⟩ := ha
    obtain ⟨κ, _, x', y', hx', hy', hs'⟩ := hb
    refine ⟨ι ⊕ κ, inferInstance, Sum.elim x x', Sum.elim y y', ?_, ?_, ?_⟩
    · rintro (i | i) <;> simp [hx, hx']
    · rintro (i | i) <;> simp [hy, hy']
    · rw [Fintype.sum_sum_type]; simp [hs, hs']
end GlobalTheory.PicCech
