-- Prove2me | Definitions.hex_d2.hex_8c.Def_RennerSymIndep_TypeClasses
-- name    : RennerSymIndep_TypeClasses
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:38:28.680183+00:00
-- url     : https://prove2.me/theorems/d28c4fe8-1bed-5ee9-8961-52462ab9ca75
-- title:
--   Type classes $\Lambda^n_d$, $\mathcal B_\lambda$ and the vectors $\Phi_\lambda$
-- statement:
--   Let $[d]=\{1,\dots,d\}$, $\mathcal H=\mathbb C^I$ with $|I|=d$, and $(\omega_b)_{b\in[d]}$ a family of vectors of $\mathcal H$ (in Lemma 5 an orthonormal basis).
--
--   - $\Lambda^n_d$ is the set of $\lambda=(\lambda_1,\dots,\lambda_d)\in\mathbb N^d$ (zero entries allowed) with $\sum_b\lambda_b=n$.
--   - $\mathcal B_\lambda$ is the set of $(b_1,\dots,b_n)\in[d]^n$ with $|\{i:b_i=b\}|=\lambda_b$ for every $b\in[d]$.
--   - $\Phi_\lambda=\sqrt{1/|\mathcal B_\lambda|}\sum_{b\in\mathcal B_\lambda}\omega_{b_1}\otimes\cdots\otimes\omega_{b_n}\in\mathcal H^{\otimes n}$, the product vector having coordinates $x\mapsto\prod_i\omega_{b_i}(x_i)$ (p. 7).
--
--   **Formalization Note** $[d]$ is `Fin d` (labels $0,\dots,d-1$).
-- source:
--   R. Renner, Symmetry implies independence, arXiv:quant-ph/0703069v1, Lemma 5, p. 7

import Mathlib

set_option autoImplicit false

open scoped Matrix ComplexOrder

/-!
# Type classes `Λ^n_d`, `B_λ` and the vectors `Φ_λ`

Objects of Lemma 5 of *Symmetry implies independence* (R. Renner, arXiv:quant-ph/0703069v1,
p. 7). `[d] = {1, …, d}` is `Fin d`; `H = ℂ^I` with `d = |I|` and an orthonormal basis
`(ω_b)_{b ∈ [d]}`; `H^{⊗n} = EuclideanSpace ℂ (Fin n → I)`.

* `TypeClass d n = Λ^n_d`, the `d`-tuples `λ ∈ ℕ^d` (zero entries allowed) with `∑_b λ_b = n`.
* `typeSet λ = B_λ`, the `n`-tuples `(b₁, …, bₙ) ∈ [d]^n` with `|{i : bᵢ = b}| = λ_b` for all `b`.
* `typeVector ω λ = Φ_λ = √(1/|B_λ|) ∑_{b ∈ B_λ} ω_{b₁} ⊗ ⋯ ⊗ ω_{bₙ}`; the product vector has
  coordinates `x ↦ ∏ᵢ ω_{bᵢ}(xᵢ)`.
-/

noncomputable section

namespace RennerSymIndep

/-- `Λ^n_d`: the `d`-tuples of natural numbers (zero allowed) summing to `n`. -/
def TypeClass (d n : ℕ) : Type :=
  {lam : Fin d → ℕ // ∑ b, lam b = n}

instance (d n : ℕ) : Fintype (TypeClass d n) :=
  show Fintype {lam : Fin d → ℕ // ∑ b, lam b = n} from
    Fintype.subtype (Finset.Nat.antidiagonalTuple d n)
      (by intro x; simp [Finset.Nat.mem_antidiagonalTuple])

/-- `B_λ`: the `n`-tuples `b ∈ [d]^n` in which every letter `c` occurs exactly `λ_c` times. -/
def typeSet {d n : ℕ} (lam : TypeClass d n) : Finset (Fin n → Fin d) :=
  Finset.univ.filter fun b => ∀ c, (Finset.univ.filter fun i => b i = c).card = lam.1 c

/-- `Φ_λ = √(1/|B_λ|) ∑_{b ∈ B_λ} ω_{b₁} ⊗ ⋯ ⊗ ω_{bₙ} ∈ H^{⊗n}` for a family of vectors
`ω : [d] → H` (in Lemma 5 an orthonormal basis of `H`). -/
def typeVector {I : Type*} [Fintype I] {d n : ℕ} (ω : Fin d → EuclideanSpace ℂ I)
    (lam : TypeClass d n) : EuclideanSpace ℂ (Fin n → I) :=
  WithLp.toLp 2 fun x =>
    ((Real.sqrt (1 / ((typeSet lam).card : ℝ)) : ℝ) : ℂ) *
      ∑ b ∈ typeSet lam, ∏ i, ω (b i) (x i)

end RennerSymIndep


