-- Prove2me | solution 1 for AugmentedRank.exists_even_subfamily
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:24:52.946114+00:00
-- url     : https://prove2.me/submissions/dd9cd4ff-ab4a-452d-914d-12d404050d09

import Mathlib
import Definitions.hex_91.hex_25.Def_AR_Rounding

section
open Finset

namespace AugmentedRank

variable {n : ℕ}

variable (E : Finset (Finset (Fin n)))

variable {E}

lemma zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  revert z; decide

end AugmentedRank
end

open Finset
open AugmentedRank
variable {n : ℕ}
variable (E : Finset (Finset (Fin n)))
variable {E}
theorem solution {ι : Type*} (f : ι → Finset (Fin n)) (hf : ∀ j, f j ∈ E)
    (T : Finset ι) (hT : augRank E < T.card) :
    ∃ S ⊆ T, S.Nonempty ∧ Even S.card ∧ ∀ i, Even (∑ j ∈ S, ind (f j) i) := by
  classical
  set v : ι → Option (Fin n) → ZMod 2 := fun j => augCol (f j) with hv
  have hnot : ¬ LinearIndepOn (ZMod 2) v (T : Set ι) := by
    intro hli
    have hli' : LinearIndependent (ZMod 2) (fun x : (T : Set ι) => v x) := hli
    have h1 := finrank_span_eq_card hli'
    have h2 : Submodule.span (ZMod 2) (Set.range fun x : (T : Set ι) => v x) ≤
        Submodule.span (ZMod 2) (Set.range (augMatrix E).col) := by
      apply Submodule.span_mono
      rintro _ ⟨x, rfl⟩
      exact ⟨⟨f x, hf x⟩, rfl⟩
    have h3 := Submodule.finrank_mono h2
    rw [h1, ← Matrix.rank_eq_finrank_span_cols] at h3
    have h4 : Fintype.card (T : Set ι) = T.card := by simp
    unfold augRank at hT
    omega
  rw [linearIndepOn_finset_iff] at hnot
  push Not at hnot
  obtain ⟨g, hg, j₀, hj₀T, hj₀⟩ := hnot
  set S := T.filter fun j => g j ≠ 0 with hS
  have hsum : ∑ j ∈ S, v j = 0 := by
    rw [← hg, hS, sum_filter]
    refine sum_congr rfl fun j _ => ?_
    rcases zmod2_cases (g j) with h | h <;> simp [h]
  refine ⟨S, filter_subset _ _, ⟨j₀, mem_filter.2 ⟨hj₀T, hj₀⟩⟩, ?_, fun i => ?_⟩
  · have := congrFun hsum none
    simp only [Finset.sum_apply, hv, augCol, sum_const, nsmul_eq_mul, mul_one,
      Pi.zero_apply] at this
    exact (ZMod.natCast_eq_zero_iff_even).1 this
  · have := congrFun hsum (some i)
    simp only [Finset.sum_apply, hv, augCol, Pi.zero_apply] at this
    rw [← ZMod.natCast_eq_zero_iff_even]
    push_cast [ind]
    simpa using this
