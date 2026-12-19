-- Prove2me | solution 1 for DistPrefMarket.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-18T13:49:36.32218+00:00
-- url     : https://prove2.me/submissions/0438840f-cdbc-42ec-a5e5-0166611b3c2c

import Mathlib
import Definitions.hex_cd.hex_de.Def_DistPrefMarket_SchoolModel

open DistPrefMarket in
theorem solution {Student : Type*} [Fintype Student] [DecidableEq Student] [Nonempty Student]
    (M : SchoolModel Student) (Ch : ChoiceRule Student) (hCh : IsChoiceRule M Ch) :
    (NonWasteful M Ch ∧ DistributionallyMaximal M Ch) ↔
      ∀ A, Ch A ∈ frontier M A := by
  constructor
  · rintro ⟨hNW, hDM⟩ A
    refine ⟨⟨(hCh A).1, hNW A⟩, ?_⟩
    rintro ⟨C, ⟨hCA, hCc⟩, hC⟩
    exact hDM A C hCA (by rw [hCc, hNW A]) hC
  · intro h
    refine ⟨fun A => (h A).1.2, ?_⟩
    intro A B hBA hBc hB
    exact (h A).2 ⟨B, ⟨hBA, by rw [hBc, (h A).1.2]⟩, hB⟩
