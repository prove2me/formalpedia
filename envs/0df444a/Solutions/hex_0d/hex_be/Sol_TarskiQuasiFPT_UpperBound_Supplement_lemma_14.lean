-- Prove2me | solution 1 for TarskiQuasiFPT.UpperBound.Supplement.lemma_14
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:38:00.641205+00:00
-- url     : https://prove2.me/submissions/f881c23b-c8c7-433d-8c79-150e1400e29c

import Definitions.hex_b2.hex_21.Def_TarskiQuasiFPT_UpperBound_Supplement_LowerBound

open TarskiQuasiFPT.UpperBound TarskiQuasiFPT.UpperBound.Supplement

theorem solution {n k : ℕ} (H : Point n k → Point n k) (P : Point n k)
    (hP : ∀ x, H x = x ↔ x = P) (x u : Point n k) :
    G H (x, u) = (x, u) ↔ x = P ∧ u = complement P := by
  have hinv (z : Point n k) : complement (complement z) = z := by
    funext i
    exact Fin.rev_rev _
  constructor
  · intro h
    have hx : H x = x := congrArg Prod.fst h
    have hu : complement (H (complement u)) = u := congrArg Prod.snd h
    have hfix := congrArg complement hu
    rw [hinv] at hfix
    have he := (hP _).mp hfix
    exact ⟨(hP x).mp hx, by rw [← he, hinv]⟩
  · rintro ⟨rfl, rfl⟩
    have hp := (hP _).mpr rfl
    simp only [G, hp, hinv]
