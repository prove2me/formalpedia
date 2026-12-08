-- Prove2me | Definitions.hex_d1.hex_76.Def_PPTCost_Werner
-- name    : PPTCost_Werner
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T04:42:28.412168+00:00
-- url     : https://prove2.me/theorems/d17692c0-6475-5f4c-829f-dcfc4fc952ca
-- title:
--   Werner states $\rho_p=p\frac{\mathbb 1-F}{d(d-1)}+(1-p)\frac{\mathbb 1+F}{d(d+1)}$, $\sigma_a$ and $\sigma_s$
-- statement:
--   On $\mathbb C^d\otimes\mathbb C^d$ let $F$ be the flip operator, $F|ij\rangle=|ji\rangle$. For $d\ge2$ and $p\in[0,1]$ the **Werner state** is
--   $$\rho_p=p\,\frac{\mathbb 1-F}{d(d-1)}+(1-p)\,\frac{\mathbb 1+F}{d(d+1)}.$$
--   The **anti-symmetric Werner state** is $\sigma_a=\rho_1=(\mathbb 1-F)/(d(d-1))$ and the **symmetric Werner state** is $\sigma_s=\rho_0=(\mathbb 1+F)/(d(d+1))$, so $\rho_p=p\sigma_a+(1-p)\sigma_s$ (Fig. 1).
--
--   **Formalization Note** Indices are $0,\dots,d-1$ (`Fin d`). The formula is defined for every natural $d$ and real $p$; the statements using it assume $d\ge2$ and $p\in[0,1]$, where $\rho_p$ is a state.
-- source:
--   K. Audenaert, M. B. Plenio, J. Eisert, The entanglement cost under operations preserving the positivity of partial transpose, arXiv:quant-ph/0207146v1, proof of Lemma 2, p. 3 (PDF p. 3); Fig. 1, p. 4 (PDF p. 4)

import Mathlib
import Definitions.hex_61.hex_88.Def_QAlgorithms_Papers_Independent_Extend50_P16

open QAlgorithms.Papers.Independent.Extend50.P16 (BipMat)

noncomputable section

namespace PPTCost

/-!
# Werner states on `ℂ^d ⊗ ℂ^d`

Audenaert, Plenio, Eisert, arXiv:quant-ph/0207146v1, proof of Lemma 2 (p. 3, PDF p. 3) and
Fig. 1 (p. 4, PDF p. 4).
-/

/-- The flip operator `F|ij⟩ = |ji⟩` on `ℂ^d ⊗ ℂ^d`: `⟨ij|F|kl⟩ = δ_{il} δ_{jk}`. -/
def flipOp (d : ℕ) : BipMat (Fin d) (Fin d) :=
  fun x y => if x.1 = y.2 ∧ x.2 = y.1 then 1 else 0

/-- The Werner state
`ρ_p = p (𝟙 − F)/(d(d−1)) + (1 − p)(𝟙 + F)/(d(d+1))` (p. 3); it is a state for `d ≥ 2` and
`p ∈ [0, 1]`, and `ρ_p = p σ_a + (1 − p) σ_s` (Fig. 1). -/
def wernerState (d : ℕ) (p : ℝ) : BipMat (Fin d) (Fin d) :=
  ((p / ((d : ℝ) * ((d : ℝ) - 1)) : ℝ) : ℂ) • (1 - flipOp d) +
    (((1 - p) / ((d : ℝ) * ((d : ℝ) + 1)) : ℝ) : ℂ) • (1 + flipOp d)

/-- The anti-symmetric Werner state `σ_a = (𝟙 − F)/(d(d−1)) = ρ_1` (Lemma 3, p. 4). -/
def antisymmetricWerner (d : ℕ) : BipMat (Fin d) (Fin d) := wernerState d 1

/-- The symmetric Werner state `σ_s = (𝟙 + F)/(d(d+1)) = ρ_0` (Fig. 1, p. 4). -/
def symmetricWerner (d : ℕ) : BipMat (Fin d) (Fin d) := wernerState d 0

example : flipOp 2 (0, 1) (1, 0) = 1 := by simp [flipOp]

example : flipOp 2 (0, 1) (0, 1) = 0 := by simp [flipOp]

end PPTCost


