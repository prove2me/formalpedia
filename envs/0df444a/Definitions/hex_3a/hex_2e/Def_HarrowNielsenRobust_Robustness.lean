-- Prove2me | Definitions.hex_3a.hex_2e.Def_HarrowNielsenRobust_Robustness
-- name    : HarrowNielsenRobust_Robustness
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:07:09.609478+00:00
-- url     : https://prove2.me/theorems/3a2ec180-61a9-57ae-8d99-2f77f0a87d67
-- title:
--   Robustness of states $R(\rho\|\sigma)$, $R_r(\rho)$, $R(\rho)$, $R_g(\rho)$ and of gates $R(\mathcal E\|\mathcal F)$, $R_r$, $R_s$, $R_g$
-- statement:
--   All robustness values lie in $[0,\infty]$; $+\infty$ when no admissible $t$ exists (p. 7).
--
--   - $R(\rho\|\sigma)=\inf\{t\ge0:\rho+t\sigma\text{ is separable}\}$ for the $C:D$ cut (Eq. (38), unnormalized form), $R_r(\rho)=R(\rho\|I/(d_Cd_D))$, $R(\rho)=\inf_{\sigma\text{ separable state}}R(\rho\|\sigma)$, $R_g(\rho)=\inf_{\sigma\text{ density matrix}}R(\rho\|\sigma)$.
--   - For maps on $AB$: $R(\mathcal E\|\mathcal F)=\inf\{t\ge0:\mathcal E+t\mathcal F\text{ is separable}\}$ (Eq. (50)), $R_r(\mathcal E)=R(\mathcal E\|\mathcal D)$ with $\mathcal D$ the completely depolarizing channel of $AB$ (Eq. (52)), $R_s(\mathcal E)=\inf\{R(\mathcal E\|\mathcal F):\mathcal F\text{ separable gate}\}$, $R_g(\mathcal E)=\inf\{R(\mathcal E\|\mathcal F):\mathcal F\text{ gate}\}$ (p. 11).
--
--   The cut is the product structure of the index type: $A:B$ for $a\times b$; $A:BC$ for $a\times(b\times c)$ (superscripts $R^{A:BC}$ of pp. 8-9).
--
--   **Formalization Note** Each robustness is an infimum in `ℝ≥0∞` over `t : ℝ≥0` (or over the admissible noise), never a closed formula, so the paper's formulas (43), (55), (77) are theorems. The paper writes "smallest"/"min"; attainment is not built into the definitions.
-- source:
--   arXiv:quant-ph/0301108v1, Eqs. (38)-(39) and Sec. IV (pp. 7-8); Eqs. (50), (52) (p. 9); Sec. V B 1 (p. 11)

import Mathlib
import Definitions.hex_de.hex_d9.Def_HarrowNielsenRobust_Basic

set_option autoImplicit false

open Matrix ComplexOrder Kronecker
open scoped ENNReal NNReal

/-!
Robustness of quantum states (Sec. IV, pp. 7–8) and of quantum gates (Sec. V, pp. 9, 11) in
Harrow–Nielsen, arXiv:quant-ph/0301108v1.

Every robustness is the infimum, in `ℝ≥0∞`, of the admissible `t ≥ 0`; it is `+∞ = ⊤` when no `t`
is admissible (p. 7: "R(ρ‖σ) ≡ +∞ if no value of t exists"). The unnormalized forms `ρ + tσ`,
`E + tF` are used (equivalent to Eqs. (38) and (50), p. 7 and p. 9). The bipartite cut is the
product structure of the index type: `C : D` for operators on `c × d`, `A : B` for maps on
`a × b`; other cuts (e.g. `A : BC`) are obtained by choosing the index types (`a × (b × c)`).
-/

namespace HarrowNielsenRobust

/-- The robustness `R(ρ‖σ)` of `ρ` relative to `σ` (Eq. (38), p. 7) for the `C : D` cut: the least
`t ≥ 0` such that `ρ + tσ` is separable, `⊤` if there is none. -/
noncomputable def relRobState {c d : Type*} (ρ σ : Matrix (c × d) (c × d) ℂ) : ℝ≥0∞ :=
  ⨅ (t : ℝ≥0) (_ : IsSepOp (ρ + ((t : ℝ) : ℂ) • σ)), (t : ℝ≥0∞)

/-- The random robustness `R_r(ρ) = R(ρ‖I/(d_C d_D))` of a state (p. 7). -/
noncomputable def randomRobState {c d : Type*} [Fintype c] [Fintype d] [DecidableEq c]
    [DecidableEq d] (ρ : Matrix (c × d) (c × d) ℂ) : ℝ≥0∞ :=
  relRobState ρ ((1 / ((Fintype.card c : ℂ) * (Fintype.card d : ℂ))) • (1 : Matrix (c × d) (c × d) ℂ))

/-- The robustness `R(ρ)` (p. 7): the infimum of `R(ρ‖σ)` over separable states `σ`. -/
noncomputable def robState {c d : Type*} [Fintype c] [Fintype d] (ρ : Matrix (c × d) (c × d) ℂ) :
    ℝ≥0∞ :=
  ⨅ (σ : Matrix (c × d) (c × d) ℂ) (_ : IsSepState σ), relRobState ρ σ

/-- The global robustness `R_g(ρ)` (p. 8): the infimum of `R(ρ‖σ)` over all density matrices
`σ`. -/
noncomputable def globalRobState {c d : Type*} [Fintype c] [Fintype d]
    (ρ : Matrix (c × d) (c × d) ℂ) : ℝ≥0∞ :=
  ⨅ (σ : Matrix (c × d) (c × d) ℂ) (_ : IsDensity σ), relRobState ρ σ

/-- The robustness `R(E‖F)` of a gate `E` relative to `F` (Eq. (50), p. 9) for the `A : B` cut:
the least `t ≥ 0` such that `E + tF` is a separable quantum operation, `⊤` if there is none. -/
noncomputable def relRob {a b : Type*} [Fintype a] [Fintype b]
    (E F : MatrixMap (a × b) (a × b) ℂ) : ℝ≥0∞ :=
  ⨅ (t : ℝ≥0) (_ : IsSeparableOp (E + ((t : ℝ) : ℂ) • F)), (t : ℝ≥0∞)

/-- The random robustness `R_r(E) = R(E‖D)` of a gate (Eq. (52), p. 9), `D` the completely
depolarizing channel of `AB`. -/
noncomputable def randomRob {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (E : MatrixMap (a × b) (a × b) ℂ) : ℝ≥0∞ :=
  relRob E (depol (a × b))

/-- The separable robustness `R_s(E)` (p. 11): the infimum of `R(E‖F)` over separable,
trace-preserving quantum operations `F`. -/
noncomputable def sepRob {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (E : MatrixMap (a × b) (a × b) ℂ) : ℝ≥0∞ :=
  ⨅ (F : MatrixMap (a × b) (a × b) ℂ) (_ : IsChannel F ∧ IsSeparableOp F), relRob E F

/-- The global robustness `R_g(E)` (p. 11): the infimum of `R(E‖F)` over all trace-preserving
quantum operations `F`. -/
noncomputable def globalRob {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (E : MatrixMap (a × b) (a × b) ℂ) : ℝ≥0∞ :=
  ⨅ (F : MatrixMap (a × b) (a × b) ℂ) (_ : IsChannel F), relRob E F

end HarrowNielsenRobust


