-- Prove2me | solution 1 for PvsNP.tagged_suffix_collision_bound
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T03:33:02.660817+00:00
-- url     : https://prove2.me/submissions/a9d809f2-64fa-40a3-bfe9-2600fb9c85fa

import Mathlib

set_option autoImplicit false

/-- Independent donors in each shared-tag class collide at most as often
as the global projection multiplicity allows. Each tag class is weighted
by its cardinality, so sharing the tag does not multiply a comparator's
soundness error by the number of tags. -/
theorem solution {Input Tag Projection : Type}
    [DecidableEq Tag] [DecidableEq Projection]
    (inputs : Finset Input) (tags : Finset Tag)
    (tag : Input → Tag) (projection : Input → Projection) (bound : ℕ)
    (multiplicity : ∀ key, (inputs.filter fun x => projection x = key).card ≤ bound) :
    let fiber := fun t => inputs.filter fun x => tag x = t
    let pairs := fun t => ∑ x ∈ fiber t, ((fiber t).filter fun y => projection y = projection x).card
    (∑ t ∈ tags, (pairs t : ℚ) / ((fiber t).card : ℚ)) ≤ (tags.card : ℚ) * bound := by
  dsimp only
  let fiber := fun t => inputs.filter fun x => tag x = t
  let pairs := fun t => ∑ x ∈ fiber t, ((fiber t).filter fun y => projection y = projection x).card
  change (∑ t ∈ tags, (pairs t : ℚ) / ((fiber t).card : ℚ)) ≤ (tags.card : ℚ) * bound
  have localCount (t : Tag) : pairs t ≤ (fiber t).card * bound := by
    calc
      pairs t ≤ ∑ x ∈ fiber t, bound := by
        apply Finset.sum_le_sum
        intro x _
        apply le_trans (Finset.card_le_card _) (multiplicity (projection x))
        intro y mem
        obtain ⟨inFiber, same⟩ := Finset.mem_filter.mp mem
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp inFiber).1, same⟩
      _ = (fiber t).card * bound := by simp
  have weighted (t : Tag) : (pairs t : ℚ) / ((fiber t).card : ℚ) ≤ bound := by
    by_cases empty : (fiber t).card = 0
    · simp [empty]
    · have positive : (0 : ℚ) < ((fiber t).card : ℚ) := by
        exact_mod_cast Nat.pos_of_ne_zero empty
      apply (div_le_iff₀ positive).mpr
      rw [mul_comm]
      exact_mod_cast localCount t
  calc
    (∑ t ∈ tags, (pairs t : ℚ) / ((fiber t).card : ℚ)) ≤ ∑ _ ∈ tags, (bound : ℚ) :=
      Finset.sum_le_sum (fun t _ => weighted t)
    _ = (tags.card : ℚ) * bound := by simp
