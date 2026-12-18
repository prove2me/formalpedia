-- Prove2me | Definitions.hex_15.hex_56.Def_RiskBasedADL_SAA
-- name    : RiskBasedADL_SAA
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:15:10.330099+00:00
-- url     : https://prove2.me/theorems/15565a35-a957-5e4a-9b1e-a8e6c77f5974
-- title:
--   SAA objective (21), consensus problem (22), scaled ADMM run (23)–(25) with Algorithm 1 start, $L^\star_S$, dual optimal points
-- statement:
--   **SAA (p. 22).** Scenarios $\Delta p^{(1)},\dots,\Delta p^{(S)}\in\mathbb R^d$ give
--   $$f_i(x_i)=\tfrac1S\sum_s(-E_i-(q_i-x_i)^\top\Delta p^{(s)})_++I_{Y_i}(x_i)\quad(21).$$
--   The consensus problem (22) is $\min\sum_if_i(x_i)+I_C(z)$ subject to $x=z$, with $C=\{z:\sum_iz_i=Q\}$.
--
--   **Scaled ADMM iteration:**
--   - (23) $x^{k+1}_i\in\arg\min_{Y_i}\{f_i+\tfrac\rho2\|x_i-(z^k_i-u^k_i)\|^2\}$;
--   - (24) $z^{k+1}=\Pi_C(x^{k+1}+u^k)$;
--   - (25) $u^{k+1}=u^k+x^{k+1}-z^{k+1}$.
--
--   Algorithm 1 (p. 75) starts from any $z^0$ and $u^0=0$.
--
--   **Further objects:**
--   - $L^\star_S$ is the optimal value of the SAA problem.
--   - A dual optimal point maximizes the Lagrange dual $d(y)=\inf_x\{\sum_if_i(x_i)+y^\top x\}+\inf_z\{I_C(z)-y^\top z\}$.
--
--   **Formalization Note** The functions $f_i$, $I_C$ and $d$ are extended-real valued. $L^\star_S$ is the infimum over the feasible set, which is attained when that set is nonempty.
-- source:
--   Campbell, Hey, Moallemi, Nutz, Risk-Based Auto-Deleveraging, arXiv:2603.15963v2, eqs. (21)–(25), p. 22; Algorithm 1 and Proposition C.1, p. 75

import Mathlib
import Definitions.hex_e7.hex_71.Def_RiskBasedADL_MultiAsset

open Classical

namespace RiskBasedADL

namespace MultiAssetModel

variable {n d : ℕ} (M : MultiAssetModel n d)

/-- The SAA loss part of `fᵢ` (eq. (21), arXiv:2603.15963v2, p. 22): for scenarios
`∆p^(1), …, ∆p^(S) ∈ ℝᵈ` (`∆p^(s) = pτ − p_T^(s)`),
`(1/S) ∑ₛ (−Eᵢ − (qᵢ − xᵢ)ᵀ ∆p^(s))₊`. -/
noncomputable def saaLoss {S : ℕ} (dp : Fin S → Fin d → ℝ) (i : Fin n) (xi : Fin d → ℝ) : ℝ :=
  (1 / (S : ℝ)) * ∑ s, max (-M.E i - ∑ k, (M.q i k - xi k) * dp s k) 0

/-- `fᵢ(xᵢ) = saaLoss + I_{Yᵢ}(xᵢ)` (eq. (21), p. 22), extended-real valued: the indicator of the
box is `0` on `Yᵢ` and `+∞` off it. -/
noncomputable def saaF {S : ℕ} (dp : Fin S → Fin d → ℝ) (i : Fin n) (xi : Fin d → ℝ) : EReal :=
  if xi ∈ M.Y i then ((M.saaLoss dp i xi : ℝ) : EReal) else ⊤

/-- The market-clearing set `C = {z ∈ (ℝᵈ)ⁿ : ∑ᵢ zᵢ = Q}` (p. 22). -/
def clearingSet : Set (Fin n → Fin d → ℝ) :=
  {z | ∑ i, z i = M.Q}

/-- The indicator `I_C(z)`: `0` on `C`, `+∞` off it (eq. (22), p. 22). -/
noncomputable def indC (z : Fin n → Fin d → ℝ) : EReal :=
  if z ∈ M.clearingSet then 0 else ⊤

/-- The optimal value `L⋆_S` of the SAA problem `min {∑ᵢ fᵢ(xᵢ) : ∑ᵢ xᵢ = Q}` (p. 22;
Proposition C.1, p. 75).

**Formalization Note** Written as `sInf` of the finite values over the feasible set
`{x : xᵢ ∈ Yᵢ, ∑ᵢ xᵢ = Q}` (= `M.feasible`); Proposition C.1 assumes this set nonempty, the values
are `≥ 0` and the set is compact, so the infimum is the attained minimum. -/
noncomputable def saaOptVal {S : ℕ} (dp : Fin S → Fin d → ℝ) : ℝ :=
  sInf {val | ∃ x ∈ M.feasible, val = ∑ i, M.saaLoss dp i (x i)}

/-- The Lagrange dual function of the consensus problem (22) (p. 22), for the multiplier `y` of
`x − z = 0` and the Lagrangian `∑ᵢ fᵢ(xᵢ) + I_C(z) + yᵀ(x − z)`:
`d(y) = inf_x {∑ᵢ fᵢ(xᵢ) + yᵀx} + inf_z {I_C(z) − yᵀz}`, in `EReal` (the second infimum is `−∞`
unless `y` is orthogonal to the directions of `C`). -/
noncomputable def saaDualFn {S : ℕ} (dp : Fin S → Fin d → ℝ) (y : Fin n → Fin d → ℝ) : EReal :=
  (⨅ x ∈ {x : Fin n → Fin d → ℝ | ∀ i, x i ∈ M.Y i},
      ((∑ i, M.saaLoss dp i (x i) + ∑ i, ∑ k, y i k * x i k : ℝ) : EReal)) +
    ⨅ z ∈ M.clearingSet, ((-(∑ i, ∑ k, y i k * z i k) : ℝ) : EReal)

/-- `y` is a **dual optimal point** of (22): it maximizes the dual function `saaDualFn`. -/
def IsSAADualOptimal {S : ℕ} (dp : Fin S → Fin d → ℝ) (y : Fin n → Fin d → ℝ) : Prop :=
  ∀ y' : Fin n → Fin d → ℝ, M.saaDualFn dp y' ≤ M.saaDualFn dp y

/-- Squared Euclidean norm `‖w‖₂²` on `(ℝᵈ)ⁿ`. -/
def sqNorm (w : Fin n → Fin d → ℝ) : ℝ :=
  ∑ i, ∑ k, w i k ^ 2

/-- **A run of the scaled ADMM iteration (23)–(25)** with penalty `ρ` (p. 22), started as in
Algorithm 1 (p. 75): any `z⁰` and `u⁰ = 0`; for every `k`,
(23) `x^{k+1}_i ∈ argmin_{xᵢ ∈ Yᵢ} {fᵢ(xᵢ) + (ρ/2)‖xᵢ − cᵢᵏ‖₂²}` with `cᵢᵏ = zᵢᵏ − uᵢᵏ`;
(24) `z^{k+1} = Π_C(x^{k+1} + uᵏ)`, the Euclidean projection onto `C`;
(25) `u^{k+1} = uᵏ + x^{k+1} − z^{k+1}`.
`x⁰` is unused. -/
def IsADMMRun {S : ℕ} (dp : Fin S → Fin d → ℝ) (ρ : ℝ)
    (x z u : ℕ → Fin n → Fin d → ℝ) : Prop :=
  u 0 = 0 ∧ ∀ k : ℕ,
    (∀ i, x (k + 1) i ∈ M.Y i ∧ ∀ yi ∈ M.Y i,
      M.saaLoss dp i (x (k + 1) i) + ρ / 2 * ∑ j, (x (k + 1) i j - (z k i j - u k i j)) ^ 2 ≤
        M.saaLoss dp i yi + ρ / 2 * ∑ j, (yi j - (z k i j - u k i j)) ^ 2) ∧
    (z (k + 1) ∈ M.clearingSet ∧ ∀ w ∈ M.clearingSet,
      sqNorm (x (k + 1) + u k - z (k + 1)) ≤ sqNorm (x (k + 1) + u k - w)) ∧
    u (k + 1) = u k + x (k + 1) - z (k + 1)

end MultiAssetModel

end RiskBasedADL


