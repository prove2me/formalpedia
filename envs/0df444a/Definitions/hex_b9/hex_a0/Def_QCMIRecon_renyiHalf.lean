-- Prove2me | Definitions.hex_b9.hex_a0.Def_QCMIRecon_renyiHalf
-- name    : QCMIRecon_renyiHalf
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:24:12.357113+00:00
-- url     : https://prove2.me/theorems/b9a0620b-d76e-598d-9f2f-56a715504a6f
-- title:
--   Order-1/2 Rényi relative entropy $S_{1/2}(\rho\|\sigma)=-2\log F(\rho,\sigma)$
-- statement:
--   $S_{1/2}(\rho\|\sigma):=-2\log F(\rho,\sigma)$, where $F(\rho,\sigma)=\operatorname{tr}[(\sigma^{1/2}\rho\sigma^{1/2})^{1/2}]$ is the (root) fidelity. The logarithm is base 2 and $S_{1/2}=+\infty$ when $F(\rho,\sigma)=0$.
--
--   **Formalization Note** $F$ is the published `WildeQIT.rootFidelity` $\|\sqrt\rho\sqrt\sigma\|_1$, equal to $\operatorname{tr}[(\sigma^{1/2}\rho\sigma^{1/2})^{1/2}]$ for positive semidefinite arguments. The value lies in `EReal`.
-- source:
--   Brandão, Harrow, Oppenheim, Strelchuk, Quantum Conditional Mutual Information, Reconstructed States, and State Redistribution, arXiv:1411.4921v4, after Eq. (4), p. 2

import Mathlib
import Definitions.hex_30.hex_67.Def_WildeQIT_fidelity

open Matrix

namespace QCMIRecon

/-!
# Order-1/2 Rényi relative entropy

arXiv:1411.4921v4, p. 2, after Eq. (4): `S_{1/2}(ρ‖σ) := −2 log F(ρ, σ)`, the order-1/2 Rényi relative
entropy, where `F(ρ, σ) = tr[(σ^{1/2} ρ σ^{1/2})^{1/2}]` is the fidelity.

`F` is the published root fidelity `WildeQIT.rootFidelity ρ σ = ‖√ρ √σ‖₁`, which equals
`tr[(σ^{1/2} ρ σ^{1/2})^{1/2}]` for positive semidefinite `ρ, σ` (since
`|√ρ√σ|² = √σ ρ √σ`); it is the root (not squared) fidelity. The logarithm is base 2, and the value is
`+∞` when `F = 0`, where `−2 log F` is `+∞`.
-/

/-- `S_{1/2}(ρ‖σ) = −2 log₂ F(ρ, σ)` with the root fidelity `F`, and `+∞` when `F(ρ, σ) = 0`. -/
noncomputable def renyiHalf {ι : Type} [Fintype ι] [DecidableEq ι] (ρ σ : Matrix ι ι ℂ) : EReal :=
  if WildeQIT.rootFidelity ρ σ = 0 then ⊤
  else ((-2 * Real.logb 2 (WildeQIT.rootFidelity ρ σ) : ℝ) : EReal)

end QCMIRecon


