-- Prove2me | solution 2 for mo_135387
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-18T13:55:36.009038+00:00
-- url     : https://prove2.me/submissions/0c91f380-f536-426f-b31b-945338e53dde

import Mathlib

/-!
# Counter-examples for the quasi-unipotence of monodromy over an annulus?

Source: https://mathoverflow.net/questions/135387 (shenghao, 30 June 2013).
Credit: @yhay81

The question asks whether the monodromy of a polarized variation of Hodge structure over a
complex annulus must be quasi-unipotent, as it is over a punctured disk. The comments answer
no: take the Legendre family `y^2 = x(x-1)(x-λ)` and an annulus that encloses the two singular
points `0` and `1` but not `∞`. The monodromy around the annulus is then the product of the
local monodromies around `0` and `1`, which on `H^1` are the unipotent matrices
`!![1, 2; 0, 1]` and `!![1, 0; 2, 1]`; the comment states that their product `!![5, 2; 2, 1]`
is not quasi-unipotent.

The matrix part of that answer is stated here over `ℂ`: the product of these two matrices is
`!![5, 2; 2, 1]`, and no positive power of it is unipotent, i.e. `M ^ k - 1` is not nilpotent
for any `k > 0` (this is what quasi-unipotent fails to mean).

Not stated here: the geometric part (the Legendre family, its variation of Hodge structure
and the identification of its local monodromies), and the question about the universal cover
of an annulus.
-/

namespace OMA.B135387

private lemma pow_form (k : ℕ) (hk : 0 < k) :
    ∃ a b c d : ℕ, 5 ≤ a ∧ 1 ≤ d ∧
      (!![5, 2; 2, 1] : Matrix (Fin 2) (Fin 2) ℂ) ^ k = !![(a : ℂ), b; c, d] := by
  induction k with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      exact ⟨5, 2, 2, 1, le_refl _, le_refl _, by
        rw [pow_one]; ext i j; fin_cases i <;> fin_cases j <;> simp⟩
    · obtain ⟨a, b, c, d, ha, hd, he⟩ := ih h
      refine ⟨5 * a + 2 * b, 2 * a + b, 5 * c + 2 * d, 2 * c + d, by omega, by omega, ?_⟩
      rw [pow_succ, he]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

end OMA.B135387

theorem solution : ∀ U V : Matrix (Fin 2) (Fin 2) ℂ, U = !![1, 2; 0, 1] → V = !![1, 0; 2, 1] →
      U * V = !![5, 2; 2, 1] ∧ ∀ k : ℕ, 0 < k → ¬ IsNilpotent ((U * V) ^ k - 1) := by
  intro U V hU hV
  have hUV : U * V = !![5, 2; 2, 1] := by
    subst hU hV
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  refine ⟨hUV, ?_⟩
  intro k hk hnil
  rw [hUV] at hnil
  obtain ⟨a, b, c, d, ha, hd, he⟩ := OMA.B135387.pow_form k hk
  rw [he] at hnil
  have h1 := Matrix.isNilpotent_trace_of_isNilpotent hnil
  have h2 := h1.eq_zero
  rw [Matrix.trace_fin_two] at h2
  simp at h2
  have h3 : ((a : ℂ) - 1) + ((d : ℂ) - 1) = 0 := by
    have := h2
    linear_combination this
  have h4 : ((a + d : ℕ) : ℂ) = 2 := by push_cast; linear_combination h3
  have h5 : a + d = 2 := by exact_mod_cast h4
  omega
