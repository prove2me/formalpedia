-- Prove2me | Definitions.hex_ea.hex_84.Def_QuditUnruh_Lemma9Kraus
-- name    : QuditUnruh_Lemma9Kraus
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:08:04.774749+00:00
-- url     : https://prove2.me/theorems/ea846517-9d7f-5b25-bcdc-4596ab37af8e
-- title:
--   The $d+4^{d-1}$ rank-one operators of Lemma 9
-- statement:
--   For $d\ge2$: the operators $\frac1{\sqrt{d+1}}|j\rangle\langle j|$ ($j=1,\dots,d$) and $\frac1{\sqrt{4^{d-1}(d+1)}}|\psi(\vec n)\rangle\langle\psi(\vec n)|\sigma_z(\vec n)$ for $\vec n=(n_1,\dots,n_d)$ with $n_1=0$, $n_j\in\{0,1,2,3\}$, where $|\psi(\vec n)\rangle=\sum_ji^{n_j}|j\rangle$ and $\sigma_z(\vec n)=\sum_j(-1)^{n_j}|j\rangle\langle j|$.
--
--   **Formalization Note.** Indices $1,\dots,d$ are $0,\dots,d-1$ (`Fin d`); the family is indexed by `Fin d ⊕ {n : Fin d → Fin 4 // n 0 = 0}`.
-- source:
--   Jochym-O'Connor, Brádler, Wilde, Trade-off coding for universal qudit cloners motivated by the Unruh effect, arXiv:1103.0286v2, Lemma 9 (p. 9)

import Mathlib

/-!
# The rank-one operators of Lemma 9

Jochym-O'Connor, Brádler, Wilde, arXiv:1103.0286v2, Lemma 9 (p. 9): "The following operators
form a set of rank-one Kraus operators for the first block of the complementary channel of the
1 → 2 universal qudit cloner `S_2^{(d)}`, in d-dimensions,
`(1/√(d+1))|1⟩⟨1|, …, (1/√(d+1))|d⟩⟨d|, (1/√(4^{d−1}(d+1))) |ψ(n⃗)⟩⟨ψ(n⃗)|σ_z(n⃗)`, where
`|ψ(n⃗)⟩ = ∑_{j=1}^d i^{n_j}|j⟩`, `σ_z(n⃗) = ∑_{j=1}^d (−1)^{n_j}|j⟩⟨j|`, `n⃗ = (n_1, …, n_d)`,
`n_1 = 0`, `n_{j≥2} ∈ {0, 1, 2, 3}`."

Indices are `Fin d` (`|1⟩, …, |d⟩` are `0, …, d−1`); `n⃗` is a function `Fin d → Fin 4` with
`n_1 = 0` (index `0`).
-/

namespace QuditUnruh

/-- The vectors `n⃗ = (n_1, …, n_d)` with `n_1 = 0` and `n_j ∈ {0, 1, 2, 3}` (Lemma 9). -/
abbrev Lemma9Vec (d : ℕ) : Type := {n : Fin d → Fin 4 // ∀ j : Fin d, (j : ℕ) = 0 → n j = 0}

/-- `|ψ(n⃗)⟩ = ∑_j i^{n_j}|j⟩`. -/
noncomputable def psiVec {d : ℕ} (n : Fin d → Fin 4) : Fin d → ℂ :=
  fun j => Complex.I ^ (n j : ℕ)

/-- `σ_z(n⃗) = ∑_j (−1)^{n_j}|j⟩⟨j|`. -/
def sigmaZ {d : ℕ} (n : Fin d → Fin 4) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.diagonal fun j => (-1 : ℂ) ^ (n j : ℕ)

/-- The `d + 4^{d−1}` operators of Lemma 9: `(1/√(d+1))|j⟩⟨j|` for `j = 1, …, d` (left summand)
and `(1/√(4^{d−1}(d+1))) |ψ(n⃗)⟩⟨ψ(n⃗)| σ_z(n⃗)` for the `4^{d−1}` vectors `n⃗` (right
summand). -/
noncomputable def lemma9Kraus (d : ℕ) : Fin d ⊕ Lemma9Vec d → Matrix (Fin d) (Fin d) ℂ
  | Sum.inl j =>
      ((Real.sqrt ((d : ℝ) + 1))⁻¹ : ℂ) • Matrix.of fun p q => if p = j ∧ q = j then 1 else 0
  | Sum.inr n =>
      ((Real.sqrt ((4 : ℝ) ^ (d - 1) * ((d : ℝ) + 1)))⁻¹ : ℂ) •
        (Matrix.vecMulVec (psiVec n.1) (star (psiVec n.1)) * sigmaZ n.1)

end QuditUnruh


