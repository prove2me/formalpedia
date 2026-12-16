-- Prove2me | solution 1 for BurauFaithful.moody_corollary_2_4
-- status  : ACCEPTED   (prove)
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T21:28:45.378217+00:00
-- url     : https://prove2.me/submissions/8aa59872-b725-4f0a-8619-a90994ce07b6

import Definitions.hex_af.hex_68.Def_BurauFaithful_MoodyPolynomial

set_option autoImplicit false

open BurauFaithful

theorem solution (n : ℕ) (Φ : BraidsLinksMCG.ArtinBraidGroup (n + 3))
    (h : moodyPoly n Φ ≠ 0) : burauRep (n + 3) Φ ≠ 1 := by
  intro hΦ
  apply h
  unfold moodyPoly
  rw [hΦ]
  have h20 : ((2 : Fin (n + 3)) = 0) = False := by
    simp [Fin.ext_iff, Fin.val_two, Nat.mod_eq_of_lt (show 2 < n + 3 by omega)]
  have h21 : ((2 : Fin (n + 3)) = 1) = False := by
    simp [Fin.ext_iff, Fin.val_two, Fin.val_one, Nat.mod_eq_of_lt (show 2 < n + 3 by omega),
      Nat.mod_eq_of_lt (show 1 < n + 3 by omega)]
  simp [Units.val_one, Matrix.one_apply, h20, h21]
