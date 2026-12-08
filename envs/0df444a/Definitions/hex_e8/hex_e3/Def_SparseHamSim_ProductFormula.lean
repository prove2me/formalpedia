-- Prove2me | Definitions.hex_e8.hex_e3.Def_SparseHamSim_ProductFormula
-- name    : SparseHamSim_ProductFormula
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T04:51:57.778009+00:00
-- url     : https://prove2.me/theorems/e8e3d8de-4991-5d7e-8dc1-b183c2b3dc61
-- title:
--   Product formulas, $N_{\exp}$, and the Suzuki integrators $S_2$, $S_{2k}$
-- statement:
--   Let $H=H_1+\dots+H_m$. A **product-formula simulation** is a finite list $((j_1,t_1),\dots,(j_L,t_L))$ with $j_l\in\{1,\dots,m\}$ and $t_l\in\mathbb R$; its operator is $e^{-iH_{j_1}t_1}\cdots e^{-iH_{j_L}t_L}$ and its cost is $N_{\exp}=L$ (Problem 1, p. 1). $e^{-iHt}$ is the matrix exponential.
--
--   The **Suzuki integrators** (pp. 2–3) are $S_2(\lambda)=\prod_{j=1}^m e^{H_j\lambda/2}\prod_{j'=m}^{1}e^{H_{j'}\lambda/2}$ and, for $k>1$,
--   $$S_{2k}(\lambda)=[S_{2k-2}(p_k\lambda)]^2\,S_{2k-2}((1-4p_k)\lambda)\,[S_{2k-2}(p_k\lambda)]^2,\qquad p_k=(4-4^{1/(2k-1)})^{-1}.$$
--   At $\lambda=-is$, $S_{2k}(-is)$ is written as the explicit list of its $2m\cdot5^{k-1}$ factors $e^{-icH_j}$ (neighbouring factors are not merged), and $[S_{2k}(-it/r)]^r$ as $r$ consecutive copies of the list of $S_{2k}(-it/r)$.
--
--   **Formalization Note** Indices $j$ are $0,\dots,m-1$. The value at $k=0$ is not used (the paper's $k$ is a positive integer). All lists are palindromes, so the order in which the product is read is immaterial.
-- source:
--   Berry, Ahokas, Cleve, Sanders, Efficient quantum algorithms for simulating sparse Hamiltonians, arXiv:quant-ph/0508139v2, Problem 1, p. 1; Section III, pp. 2–3

import Mathlib
import Definitions.hex_32.hex_58.Def_SparseHamSim_TraceDist

/-!
# Product formulas, `N_exp`, and the Suzuki integrators `S_2`, `S_2k`

Berry, Ahokas, Cleve, Sanders, arXiv:quant-ph/0508139v2, Problem 1 (p. 1) and Section III
(pp. 2–3).

* `evol H t = e^{−iHt}` (matrix exponential).
* A product-formula simulation for `H = H_1 + ⋯ + H_m` is a finite list
  `((j_1, t_1), …, (j_L, t_L))` with `j_l ∈ Fin m` (the paper's `1, …, m` shifted to `0, …, m−1`)
  and `t_l ∈ ℝ`; its operator is the product `e^{−iH_{j_1}t_1} ⋯ e^{−iH_{j_L}t_L}` and its cost
  is `N_exp = L` (the list length). Every list used in the paper is a palindrome, so the order in
  which the product is read does not matter for it; for the existence statements of Theorem 1
  and Eq. (2) a list and its reverse have the same length.
* `suzuki m k s` is the list of factors of `S_2k(λ)` at `λ = −is`, written out without merging
  neighbouring factors: `S_2(λ) = ∏_{j=1}^m e^{H_jλ/2} ∏_{j'=m}^{1} e^{H_{j'}λ/2}` and, for
  `k > 1`, `S_2k(λ) = [S_{2k−2}(p_kλ)]² S_{2k−2}((1 − 4p_k)λ) [S_{2k−2}(p_kλ)]²` with
  `p_k = (4 − 4^{1/(2k−1)})^{−1}` (pp. 2–3). A factor `(j, c)` stands for `e^{H_j λ c'}` with
  `λ c' = −i c`, i.e. for `e^{−i c H_j}`. The value at `k = 0` is not used (the paper's `k` is a
  positive integer) and is set to `S_2`.
* `suzukiSteps m k r t` is the list of `[S_2k(−it/r)]^r`: `r` copies of `suzuki m k (t/r)`.
-/

namespace SparseHamSim

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The evolution operator `e^{−iHt}` (matrix exponential). -/
noncomputable def evol (H : Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H)

/-- The operator of a product-formula list `L = ((j_1, t_1), …, (j_L, t_L))`:
`e^{−iH_{j_1}t_1} ⋯ e^{−iH_{j_L}t_L}` (Problem 1, p. 1). Its cost `N_exp` is `L.length`. -/
noncomputable def pfUnitary {m : ℕ} (H : Fin m → Matrix ι ι ℂ) (L : List (Fin m × ℝ)) :
    Matrix ι ι ℂ :=
  (L.map fun p => evol (H p.1) p.2).prod

/-- `S_2(λ)` at `λ = −is` (p. 2): the factors `e^{−iH_j s/2}` for `j = 1, …, m`, then for
`j = m, …, 1` (`2m` factors). -/
noncomputable def suzuki2 (m : ℕ) (s : ℝ) : List (Fin m × ℝ) :=
  (List.finRange m).map (fun j => (j, s / 2)) ++
    (List.finRange m).reverse.map (fun j => (j, s / 2))

/-- Suzuki's parameter `p_k = (4 − 4^{1/(2k−1)})^{−1}` (p. 3, used for `k > 1`). -/
noncomputable def suzukiP (k : ℕ) : ℝ :=
  (4 - (4 : ℝ) ^ ((1 : ℝ) / (2 * (k : ℝ) - 1)))⁻¹

/-- The order-`2k` Suzuki integrator `S_2k(λ)` at `λ = −is`, as an explicit list of factors
`(j, c)` meaning `e^{−i c H_j}` (pp. 2–3):
`S_2k(λ) = [S_{2k−2}(p_kλ)]² S_{2k−2}((1 − 4p_k)λ) [S_{2k−2}(p_kλ)]²` for `k > 1`. It has
`2m·5^{k−1}` factors (no merging of neighbours). -/
noncomputable def suzuki (m : ℕ) : ℕ → ℝ → List (Fin m × ℝ)
  | 0, s => suzuki2 m s
  | 1, s => suzuki2 m s
  | (k + 2), s =>
      let p := suzukiP (k + 2)
      suzuki m (k + 1) (p * s) ++ suzuki m (k + 1) (p * s) ++
        suzuki m (k + 1) ((1 - 4 * p) * s) ++ suzuki m (k + 1) (p * s) ++
          suzuki m (k + 1) (p * s)

/-- `[S_2k(−it/r)]^r` (Lemma 1, p. 3): `r` consecutive copies of the list of `S_2k(−it/r)`. -/
noncomputable def suzukiSteps (m k r : ℕ) (t : ℝ) : List (Fin m × ℝ) :=
  (List.replicate r (suzuki m k (t / r))).flatten

end SparseHamSim


