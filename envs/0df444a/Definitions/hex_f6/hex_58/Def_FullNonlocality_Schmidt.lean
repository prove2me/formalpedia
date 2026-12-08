-- Prove2me | Definitions.hex_f6.hex_58.Def_FullNonlocality_Schmidt
-- name    : FullNonlocality_Schmidt
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:38:35.364483+00:00
-- url     : https://prove2.me/theorems/f6585eee-b962-569e-b66c-2db91f17e4c3
-- title:
--   Schmidt-form vectors, $\lambda_{\max}$, $\lambda_{\min}$, the qubit state (16), product vectors and the $k$-copy vector (Secs. IV-V, pp. 5-6)
-- statement:
--   - **Schmidt coefficients** $\lambda=(\lambda_0,\dots,\lambda_{d-1})$: $\lambda_i\ge0$, $\sum_i\lambda_i=1$. The **Schmidt-form vector** is $|\psi\rangle_{AB}=\sum_{i=0}^{d-1}\sqrt{\lambda_i}\,|ii\rangle$ on $\mathbb C^d\otimes\mathbb C^d$ (Eq. (20)); $\lambda_{\max}=\max_i\lambda_i$ and $\lambda_{\min}=\min_i\lambda_i$.
--   - The two-qubit vector $\sqrt p\,|00\rangle+\sqrt{1-p}\,|11\rangle$ (Eq. (16)) is the Schmidt-form vector with $\lambda=(p,1-p)$.
--   - A vector $\psi$ on $\iota_A\times\iota_B$ is a **product** if $\psi(i,j)=u_iv_j$ for some $u,v$; a pure state is **entangled** iff its vector is not a product (Schmidt rank $\ge2$).
--   - The **$k$-copy vector** $|\psi\rangle^{\otimes k}_{AB}$, with Alice holding all $k$ A-systems and Bob all $k$ B-systems, is indexed by $\iota_A^k\times\iota_B^k$ with entries $\prod_{t<k}\psi(i_t,j_t)$.
--
--   **Formalization Note** $\lambda_{\max}$, $\lambda_{\min}$ are `⨆ i, λ i`, `⨅ i, λ i` over the finite index `Fin d`; they are the maximum and minimum whenever $d\ge1$, which holds as soon as $\sum_i\lambda_i=1$. `Real.sqrt` is applied to $\lambda_i\ge0$ only in the theorems. Schmidt indices are 0-based as in the paper.
-- source:
--   Renner, Lobo, Konderak, Augusiak, Acín, arXiv:2604.26605v1, Sec. IV, Eq. (16), p. 5; Sec. V, Eq. (20), p. 5

import Mathlib

set_option autoImplicit false

/-!
Schmidt-form pure states, entangled pure states and tensor powers (Renner, Lobo, Konderak,
Augusiak, Acín, arXiv:2604.26605v1, Sec. IV, Eq. (16), and Sec. V, Eq. (20), pp. 5-6).

Vectors of a bipartite system are coordinate functions on `ιA × ιB`.
-/

namespace FullNonlocality

/-- Schmidt coefficients: `λ_i ≥ 0` and `∑_i λ_i = 1`. -/
def IsSchmidtCoeffs {d : ℕ} (lam : Fin d → ℝ) : Prop :=
  (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1

/-- The Schmidt-form vector `|ψ⟩_AB = ∑_{i=0}^{d−1} √λ_i |ii⟩` of Eq. (20), p. 5, on
`ℂ^d ⊗ ℂ^d`. -/
noncomputable def schmidtVec {d : ℕ} (lam : Fin d → ℝ) : Fin d × Fin d → ℂ :=
  fun ij => if ij.1 = ij.2 then (Real.sqrt (lam ij.1) : ℂ) else 0

/-- The largest Schmidt coefficient `λ_max = max_i λ_i` (for `d ≥ 1`). -/
noncomputable def lamMax {d : ℕ} (lam : Fin d → ℝ) : ℝ :=
  ⨆ i, lam i

/-- The smallest Schmidt coefficient `λ_min = min_i λ_i` (for `d ≥ 1`). -/
noncomputable def lamMin {d : ℕ} (lam : Fin d → ℝ) : ℝ :=
  ⨅ i, lam i

/-- The two-qubit state `√p |00⟩ + √(1 − p) |11⟩` of Eq. (16), p. 5. -/
noncomputable def qubitState (p : ℝ) : Fin 2 × Fin 2 → ℂ :=
  schmidtVec ![p, 1 - p]

/-- A product vector `|u⟩ ⊗ |v⟩`; a pure state is entangled iff its vector is not a product. -/
def IsProduct {ιA ιB : Type} (ψ : ιA × ιB → ℂ) : Prop :=
  ∃ (u : ιA → ℂ) (v : ιB → ℂ), ∀ i j, ψ (i, j) = u i * v j

/-- The `k`-copy vector `|ψ⟩_AB^{⊗k}` with Alice holding all `k` A-systems and Bob all `k`
B-systems: indexed by `(Fin k → ιA) × (Fin k → ιB)`, with entries `∏_{t<k} ψ (i t, j t)`. -/
def tensorPowBipartite {ιA ιB : Type} (ψ : ιA × ιB → ℂ) (k : ℕ) :
    (Fin k → ιA) × (Fin k → ιB) → ℂ :=
  fun ij => ∏ t, ψ (ij.1 t, ij.2 t)

end FullNonlocality


