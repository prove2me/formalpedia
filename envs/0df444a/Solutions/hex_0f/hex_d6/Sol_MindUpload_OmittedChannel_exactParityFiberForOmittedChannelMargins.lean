-- Prove2me | solution 1 for MindUpload.OmittedChannel.exactParityFiberForOmittedChannelMargins
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T03:06:45.592122+00:00
-- url     : https://prove2.me/submissions/eeb6d3a6-be79-48d2-87d9-5b07e5fa4051

import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Basic


def sameOmissionMargins {ι : Type*} [DecidableEq ι]
    (C R : Finset ι → ℤ) : Prop :=
  ∀ (s : Finset ι) (i : ι), i ∉ s →
    C s + C (insert i s) = R s + R (insert i s)

theorem solution
    {ι : Type*} [DecidableEq ι] (C R : Finset ι → ℤ) :
    ((∀ s, 0 ≤ C s) ∧ sameOmissionMargins C R) ↔
      ∃ d : ℤ, ∀ s : Finset ι,
        C s = R s + (-1 : ℤ)^s.card * d ∧ 0 ≤ R s + (-1 : ℤ)^s.card * d := by
  have hcard : ∀ (i : ι) (s : Finset ι), i ∉ s → (insert i s).card = s.card + 1 := by
    intro i s hi
    first
      | exact Finset.card_insert_of_not_mem hi
      | exact Finset.card_insert_of_notMem hi
      | simp [hi]
  constructor
  · rintro ⟨hC, hm⟩
    have key : ∀ s : Finset ι, C s - R s = (-1 : ℤ) ^ s.card * (C ∅ - R ∅) := by
      intro s
      refine Finset.induction_on s ?_ ?_
      · simp
      · intro i s hi ih
        rw [hcard i s hi, Int.pow_succ]
        have := hm s i hi
        grind
    refine ⟨C ∅ - R ∅, fun s => ⟨?_, ?_⟩⟩
    · rw [← key s]; omega
    · rw [← key s]; have := hC s; omega
  · rintro ⟨d, hd⟩
    refine ⟨fun s => by rw [(hd s).1]; exact (hd s).2, ?_⟩
    intro s i hi
    rw [(hd s).1, (hd (insert i s)).1, hcard i s hi, Int.pow_succ]
    grind


