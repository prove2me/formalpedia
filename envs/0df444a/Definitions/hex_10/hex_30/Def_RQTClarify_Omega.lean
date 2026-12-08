-- Prove2me | Definitions.hex_10.hex_30.Def_RQTClarify_Omega
-- name    : RQTClarify_Omega
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T02:55:40.806339+00:00
-- url     : https://prove2.me/theorems/1030f2a3-1802-522a-9d70-382b820e006a
-- title:
--   The rebit matrix $J$ and the two-rebit family $\Omega_r=\tfrac14(I\otimes I+rJ\otimes J)$ (Eq. (5))
-- statement:
--   Let
--   $$
--   J=\begin{pmatrix}0&-1\\1&0\end{pmatrix},\qquad \Omega_r=\tfrac14\big(I\otimes I+r\,J\otimes J\big)\quad\text{on }\mathbb R^2\otimes\mathbb R^2,\qquad r\in\mathbb R\quad\text{(Eq. (5))}.
--   $$
--   The paper considers $|r|\le1$; the statements using $\Omega_r$ assume it.
--
--   **Formalization Note** $\mathbb R^2\otimes\mathbb R^2$ is indexed by $\{0,1\}^{\{0,1\}}$ and $\otimes$ is the published Kronecker product over subsystems `RealQT.piKron`; `JJ` is $J\otimes J$. The definition is stated for every real $r$; the range $|r|\le1$ is a hypothesis of the theorem.
-- source:
--   Hoffreumon and Woods, Clarifications on the Experimental Status of Real Quantum Theory, arXiv:2610.03644v1, Eq. (5), p. 5

import Mathlib
import Definitions.hex_68.hex_98.Def_RealQT_blockKron

namespace RQTClarify

/-!
# The rebit matrix `J` and the two-rebit family `Ω_r` (Eq. (5))

Hoffreumon and Woods, *Clarifications on the Experimental Status of Real Quantum Theory*,
arXiv:2610.03644v1, Eq. (5), Sec. 2.1, p. 5:

  `J = [[0, −1], [1, 0]]`,   `Ω_r = ¼ (I ⊗ I + r J ⊗ J)`,   `|r| ≤ 1`.

Two rebits are two subsystems with real Hilbert space `ℝ²` each; the joint space `ℝ² ⊗ ℝ²` is
indexed by `Fin 2 → Fin 2` (subsystem `0`, subsystem `1`), and `⊗` is the published Kronecker
product over subsystems `RealQT.piKron` (`(M₀ ⊗ M₁)_{x, y} = (M₀)_{x 0, y 0} (M₁)_{x 1, y 1}`).
`Omega r` is defined for every real `r`; the paper's range `|r| ≤ 1` is a hypothesis of the
statements that use it.
-/

/-- The real antisymmetric matrix `J = [[0, −1], [1, 0]]` (Eq. (5)). -/
def J : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

/-- `J ⊗ J` on two rebits. -/
def JJ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℝ := RealQT.piKron (fun _ : Fin 2 => J)

/-- `Ω_r = ¼ (I ⊗ I + r J ⊗ J)` on two rebits (Eq. (5)). -/
noncomputable def Omega (r : ℝ) : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℝ :=
  (1 / 4 : ℝ) • (RealQT.piKron (fun _ : Fin 2 => (1 : Matrix (Fin 2) (Fin 2) ℝ)) + r • JJ)

end RQTClarify


