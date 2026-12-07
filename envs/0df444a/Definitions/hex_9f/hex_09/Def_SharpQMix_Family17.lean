-- Prove2me | Definitions.hex_9f.hex_09.Def_SharpQMix_Family17
-- name    : SharpQMix_Family17
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:41:48.52928+00:00
-- url     : https://prove2.me/theorems/9f09dade-2fb7-5484-9312-ade11994f7ea
-- title:
--   The optimality family $A_\varepsilon\le B_\varepsilon$ of Eq. (17)
-- statement:
--   For $0<\varepsilon<2/3$ let $s_\varepsilon=\dfrac{\varepsilon}{2(1-\varepsilon)}$ and
--
--   $$
--   B_\varepsilon=\begin{pmatrix}1-\frac\varepsilon2&0\\0&\frac\varepsilon2\end{pmatrix},\qquad |v_\varepsilon\rangle=\begin{pmatrix}\sqrt{s_\varepsilon}\\\sqrt{1-s_\varepsilon}\end{pmatrix},\qquad A_\varepsilon=B_\varepsilon^{1/2}|v_\varepsilon\rangle\langle v_\varepsilon|B_\varepsilon^{1/2}.
--   $$
--
--   This two-dimensional family shows that the constant $1$ in the main inequality cannot be lowered, and at $\varepsilon=1/2$ it refutes the one-sided estimate $\|[A,\log B]\|_1\le p\log(1/p)$.
--
--   **Formalization Note** $B_\varepsilon^{1/2}$ is written explicitly as $\operatorname{diag}(\sqrt{1-\varepsilon/2},\sqrt{\varepsilon/2})$, the positive square root of the diagonal matrix $B_\varepsilon$. The definitions are total in $\varepsilon$; every statement restricts to $0<\varepsilon<2/3$.
-- source:
--   A. Stottmeister, Sharp Quantum Entropy Mixing Rates and the Operator Layer Cake Theorem, arXiv:2609.39814v1, Eq. (17), p. 2

import Mathlib

/-!
# The optimality family (17)

A. Stottmeister, arXiv:2609.39814v1, Eq. (17), p. 2. For `0 < ε < 2/3`:
`B_ε = diag(1 − ε/2, ε/2)`, `|v_ε⟩ = (√s_ε, √(1 − s_ε))ᵀ` with `s_ε = ε / (2(1 − ε))`, and
`A_ε = B_ε^{1/2} |v_ε⟩⟨v_ε| B_ε^{1/2}`.
-/

open Matrix

namespace SharpQMix

/-- `s_ε = ε / (2(1 − ε))` (Eq. (17)). -/
noncomputable def sEps (ε : ℝ) : ℝ := ε / (2 * (1 - ε))

/-- `B_ε = diag(1 − ε/2, ε/2)` (Eq. (17)). -/
noncomputable def Beps (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![((1 - ε / 2 : ℝ) : ℂ), ((ε / 2 : ℝ) : ℂ)]

/-- `B_ε^{1/2} = diag(√(1 − ε/2), √(ε/2))`, the positive square root of `B_ε`. -/
noncomputable def BepsSqrt (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![((Real.sqrt (1 - ε / 2) : ℝ) : ℂ), ((Real.sqrt (ε / 2) : ℝ) : ℂ)]

/-- `|v_ε⟩ = (√s_ε, √(1 − s_ε))ᵀ` (Eq. (17)). -/
noncomputable def veps (ε : ℝ) : Fin 2 → ℂ :=
  ![((Real.sqrt (sEps ε) : ℝ) : ℂ), ((Real.sqrt (1 - sEps ε) : ℝ) : ℂ)]

/-- `A_ε = B_ε^{1/2} |v_ε⟩⟨v_ε| B_ε^{1/2}` (Eq. (17)). -/
noncomputable def Aeps (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  BepsSqrt ε * Matrix.vecMulVec (veps ε) (star (veps ε)) * BepsSqrt ε

end SharpQMix


