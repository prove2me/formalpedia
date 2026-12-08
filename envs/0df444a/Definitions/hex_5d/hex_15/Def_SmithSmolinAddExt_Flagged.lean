-- Prove2me | Definitions.hex_5d.hex_15.Def_SmithSmolinAddExt_Flagged
-- name    : SmithSmolinAddExt_Flagged
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:52:16.182337+00:00
-- url     : https://prove2.me/theorems/5d157e83-34b5-5e25-a3b5-1c2efee162ff
-- title:
--   Probability vectors, the flagged channel $\sum_ip_i\mathcal N_i\otimes|i\rangle\langle i|$ and the conjugated channel $c^\dagger\mathcal N(c\rho c^\dagger)c$
-- statement:
--   * A **probability vector** on a finite set $I$: $p_i\ge0$, $\sum_ip_i=1$; the two-point vector $(p,1-p)$ for $p\in[0,1]$ and the uniform vector $1/|I|$.
--   * The **flagged channel** $\mathcal T(\rho)=\sum_ip_i\mathcal N_i(\rho)\otimes|i\rangle\langle i|$ from $A$ to $B\otimes\mathbb C^I$ (flag the second factor), with Kraus operators $\sqrt{p_i}\,K^{(i)}_k\otimes|i\rangle$.
--   * For a unitary $c$, the **conjugated channel** $\rho\mapsto c^\dagger\mathcal N(c\rho c^\dagger)c$, Kraus operators $c^\dagger K_kc$.
--
--   **Formalization Note** The completeness relations are proved in the definitions.
-- source:
--   Smith, Smolin, Additive extensions of a quantum channel, arXiv:0712.2471v1, Lemma 4, Eq. (10) and Section III.C, Eq. (14), PDF p. 2; Eq. (24), PDF p. 3; Section IV.B, PDF p. 5

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel

/-!
Smith, Smolin, *Additive extensions of a quantum channel*, arXiv:0712.2471v1, Lemma 4, Eq. (10)
and Section III.C, Eq. (14) (PDF p. 2): the flagged channel `Σᵢ pᵢ Nᵢ ⊗ |i⟩⟨i|`; Eq. (24) and
Section IV.B (PDF pp. 3, 5): the conjugated channel `ρ ↦ c† N(c ρ c†) c`.
-/

open Matrix

namespace SmithSmolinAddExt

open WildeQIT

/-- A probability vector on a finite index type: `pᵢ ≥ 0`, `Σᵢ pᵢ = 1`. -/
structure ProbVec (I : Type) [Fintype I] where
  /-- The weights. -/
  p : I → ℝ
  nonneg : ∀ i, 0 ≤ p i
  sum_eq_one : ∑ i, p i = 1

/-- The two-point probability vector `(p, 1 − p)` on `Fin 2`, for `p ∈ [0, 1]`. -/
def ProbVec.two (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) : ProbVec (Fin 2) where
  p := ![p, 1 - p]
  nonneg i := by fin_cases i <;> simp [hp.1, hp.2]
  sum_eq_one := by simp

/-- The uniform probability vector `1/|I|` on a nonempty finite type. -/
noncomputable def ProbVec.uniform (I : Type) [Fintype I] [Nonempty I] : ProbVec I where
  p _ := 1 / (Fintype.card I : ℝ)
  nonneg _ := by positivity
  sum_eq_one := by
    have : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [Finset.sum_const, Finset.card_univ, this]

/-- **Flagged channel** `T(ρ) = Σᵢ pᵢ Nᵢ(ρ) ⊗ |i⟩⟨i|` (Lemma 4, Eq. (10); Eq. (14); Eq. (24); the
BB84 extension on PDF p. 5), from `A` to `B ⊗ ℂ^I`, the flag `|i⟩` the second factor. Kraus
operators `√pᵢ Kᵢₖ ⊗ |i⟩`, indexed by pairs `(i, k)` with `k` a Kraus index of `Nᵢ`. -/
noncomputable def flagged {I a b : Type} [Fintype I] [DecidableEq I] [Fintype a] [Fintype b]
    [DecidableEq a] (p : ProbVec I) (N : I → QChannel a b) : QChannel a (b × I) where
  ι := Σ i, (N i).ι
  K ik := Matrix.of fun y x => if y.2 = ik.1 then (Real.sqrt (p.p ik.1) : ℂ) * (N ik.1).K ik.2 y.1 x
    else 0
  complete := by
    ext x x'
    have key : ∀ i, ∑ k : (N i).ι, ∑ w : b,
        star ((N i).K k w x) * (N i).K k w x' = (1 : Matrix a a ℂ) x x' := by
      intro i
      rw [← (N i).complete]
      simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    have hs : ∀ i, (star (Real.sqrt (p.p i) : ℂ)) * (Real.sqrt (p.p i) : ℂ) = (p.p i : ℂ) := by
      intro i
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (p.nonneg i)]
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Fintype.sum_sigma, Fintype.sum_prod_type]
    have h3 : ∀ (i : I) (k : (N i).ι) (w : b),
        ∑ j : I, star (if j = i then (Real.sqrt (p.p i) : ℂ) * (N i).K k w x else 0) *
          (if j = i then (Real.sqrt (p.p i) : ℂ) * (N i).K k w x' else 0) =
        (p.p i : ℂ) * (star ((N i).K k w x) * (N i).K k w x') := by
      intro i k w
      rw [Finset.sum_eq_single i]
      · simp only [if_true, star_mul']
        rw [← hs i]; ring
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ i) h
    simp_rw [h3, ← Finset.mul_sum, key, ← Finset.sum_mul]
    rw [← Complex.ofReal_sum, p.sum_eq_one, Complex.ofReal_one, one_mul]

/-- **Conjugated channel** `ρ ↦ c† N(c ρ c†) c` for a unitary `c` (the summands of Eq. (24),
PDF p. 3, and `Y N(Y ρ Y) Y` on PDF p. 5): Kraus operators `c† Kₖ c`. -/
noncomputable def conjChannel {a : Type} [Fintype a] [DecidableEq a]
    (c : Matrix.unitaryGroup a ℂ) (N : QChannel a a) : QChannel a a where
  ι := N.ι
  K k := (c : Matrix a a ℂ)ᴴ * N.K k * (c : Matrix a a ℂ)
  complete := by
    have h1 : (c : Matrix a a ℂ) * (c : Matrix a a ℂ)ᴴ = 1 := by
      have := c.2; rw [Matrix.mem_unitaryGroup_iff] at this; simpa [Matrix.star_eq_conjTranspose]
        using this
    have h2 : (c : Matrix a a ℂ)ᴴ * (c : Matrix a a ℂ) = 1 := by
      have := c.2; rw [Matrix.mem_unitaryGroup_iff'] at this; simpa [Matrix.star_eq_conjTranspose]
        using this
    calc ∑ k, ((c : Matrix a a ℂ)ᴴ * N.K k * (c : Matrix a a ℂ))ᴴ *
          ((c : Matrix a a ℂ)ᴴ * N.K k * (c : Matrix a a ℂ))
        = ∑ k, (c : Matrix a a ℂ)ᴴ * ((N.K k)ᴴ * N.K k) * (c : Matrix a a ℂ) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          calc ((c : Matrix a a ℂ)ᴴ * N.K k * (c : Matrix a a ℂ))ᴴ *
                ((c : Matrix a a ℂ)ᴴ * N.K k * (c : Matrix a a ℂ))
              = (c : Matrix a a ℂ)ᴴ * (N.K k)ᴴ * ((c : Matrix a a ℂ) * (c : Matrix a a ℂ)ᴴ) *
                  N.K k * (c : Matrix a a ℂ) := by
                simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
                  Matrix.mul_assoc]
            _ = _ := by rw [h1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (c : Matrix a a ℂ)ᴴ * (∑ k, (N.K k)ᴴ * N.K k) * (c : Matrix a a ℂ) := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ = 1 := by rw [N.complete, Matrix.mul_one, h2]

end SmithSmolinAddExt


