-- Prove2me | solution 1 for BurauFaithful.moody_theorem_2_3
-- status  : ACCEPTED   (prove)
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T21:28:41.311724+00:00
-- url     : https://prove2.me/submissions/237d8fba-9013-45f8-83f1-31d95cc43610

import Definitions.hex_af.hex_68.Def_BurauFaithful_MoodyPolynomial

set_option autoImplicit false

open BurauFaithful

theorem solution (n : ℕ) (Φ Γ : BraidsLinksMCG.ArtinBraidGroup (n + 3))
    (h : moodyPoly n (Φ * Γ) ≠ moodyPoly n Γ) : burauRep (n + 3) Φ ≠ 1 := by
  intro hΦ
  apply h
  unfold moodyPoly
  rw [map_mul, hΦ, one_mul]
