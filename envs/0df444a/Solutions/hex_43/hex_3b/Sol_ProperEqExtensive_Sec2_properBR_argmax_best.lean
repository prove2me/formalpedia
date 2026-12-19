-- Prove2me | solution 1 for ProperEqExtensive.Sec2.properBR_argmax_best
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T15:17:10.001355+00:00
-- url     : https://prove2.me/submissions/88fe7133-2d63-4cf6-b1d3-7ada92b22a43

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

namespace ProperEqExtensive.Sec2

open ProperEqExtensive

theorem properBR_argmax_best' {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)]
    (G : NFGame ι S) (ε : ℝ) (hε : ε < 1) (i : ι) (π : ∀ j, S j → ℝ)
    (hπ : G.IsEpsProperBR ε i π) (a : S i) (ha : ∀ b, π i b ≤ π i a) :
    ∀ b, G.devUtil i b π ≤ G.devUtil i a π := by
  intro b
  by_contra hlt
  push Not at hlt
  have h1 := hπ.2 a b hlt
  have hb := hπ.1.1 b
  have h2 := ha b
  nlinarith

end ProperEqExtensive.Sec2

open ProperEqExtensive in
theorem solution {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)]
    (G : NFGame ι S) (ε : ℝ) (hε : ε < 1) (i : ι) (π : ∀ j, S j → ℝ)
    (hπ : G.IsEpsProperBR ε i π) (a : S i) (ha : ∀ b, π i b ≤ π i a) :
    ∀ b, G.devUtil i b π ≤ G.devUtil i a π :=
  ProperEqExtensive.Sec2.properBR_argmax_best' G ε hε i π hπ a ha
