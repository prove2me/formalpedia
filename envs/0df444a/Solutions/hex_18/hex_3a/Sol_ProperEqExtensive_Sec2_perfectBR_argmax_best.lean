-- Prove2me | solution 1 for ProperEqExtensive.Sec2.perfectBR_argmax_best
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:49:07.15968+00:00
-- url     : https://prove2.me/submissions/a2bb44a9-901d-4e99-9497-a992e7df7072

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

namespace ProperEqExtensive.Sec2

open ProperEqExtensive

theorem perfectBR_argmax_best' {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)]
    (G : NFGame ι S) (ε : ℝ) (i : ι) (hε : ε * Fintype.card (S i) < 1) (π : ∀ j, S j → ℝ)
    (hπ : G.IsEpsPerfectBR ε i π) (a : S i) (ha : ∀ b, π i b ≤ π i a) :
    ∀ b, G.devUtil i b π ≤ G.devUtil i a π := by
  intro b
  by_contra hlt
  push Not at hlt
  obtain ⟨⟨hpos, hsum⟩, hord⟩ := hπ
  have h1 : π i a ≤ ε := hord a b hlt
  have h2 : (1 : ℝ) ≤ Fintype.card (S i) * π i a := by
    rw [← hsum]
    calc ∑ c, π i c ≤ ∑ _c : S i, π i a := Finset.sum_le_sum (fun c _ => ha c)
      _ = Fintype.card (S i) * π i a := by simp
  have hc : (0 : ℝ) ≤ Fintype.card (S i) := Nat.cast_nonneg _
  nlinarith

end ProperEqExtensive.Sec2

open ProperEqExtensive in
theorem solution {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)]
    (G : NFGame ι S) (ε : ℝ) (i : ι) (hε : ε * Fintype.card (S i) < 1) (π : ∀ j, S j → ℝ)
    (hπ : G.IsEpsPerfectBR ε i π) (a : S i) (ha : ∀ b, π i b ≤ π i a) :
    ∀ b, G.devUtil i b π ≤ G.devUtil i a π :=
  ProperEqExtensive.Sec2.perfectBR_argmax_best' G ε i hε π hπ a ha
