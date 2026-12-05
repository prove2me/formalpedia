-- Prove2me | solution 1 for WeilConjectures.ArtinApprox.Lemma512.coeff_remPoly
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:26:38.631473+00:00
-- url     : https://prove2.me/submissions/eedded17-d500-4ede-921a-4912fe671c89

import Mathlib
import Definitions.hex_03.hex_1c.Def_WeilConjectures_ArtinApprox_Lemma512Generic

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.ArtinApprox.Lemma512.coeff_remPoly`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

namespace WeilConjectures.ArtinApprox.Lemma512

open IsLocalRing

universe u

section Polys

open Polynomial

variable {T : Type*} [CommRing T] {d : ℕ}

/-- Coefficients of `remPoly` -/
theorem _root_.solution (a : Fin d → T) (k : ℕ) :
    (remPoly a).coeff k = if h : k < d then a ⟨k, h⟩ else 0 := by
  simp only [remPoly, finsetSum_coeff, coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Fintype.sum_eq_single ⟨k, h⟩]
    · simp
    · intro l hl
      rw [if_neg]
      intro hk
      exact hl (Fin.ext hk.symm)
  · refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [if_neg]
    intro hk
    exact h (hk ▸ l.2)

end Polys

end WeilConjectures.ArtinApprox.Lemma512
end

end
