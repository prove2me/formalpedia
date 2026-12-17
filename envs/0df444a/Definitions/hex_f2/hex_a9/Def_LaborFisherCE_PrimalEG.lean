-- Prove2me | Definitions.hex_f2.hex_a9.Def_LaborFisherCE_PrimalEG
-- name    : LaborFisherCE_PrimalEG
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:44:16.570406+00:00
-- url     : https://prove2.me/theorems/f2a9c82d-481e-5801-86f5-533215be68a8
-- title:
--   (Primal EG) and its KKT conditions (conditions 1–7 of the proof of Theorem 1)
-- statement:
--   **(Primal EG)**: $\inf_{u,d>0,\;x,y\ge0}\;-\sum_iB_i\log u_i+\sum_jE_j\log d_j$ subject to $u_i\le u_i(x_i)$, $d_j(y_j)\le d_j$, $\sum_ix_{i\ell}\le\sum_jy_{j\ell}$. With multipliers $\beta_i,\alpha_j,p_\ell$ for the three families, a **KKT point** $(\bar u,\bar d,\bar x,\bar y)$ satisfies
--   1. $-B_i/\bar u_i+\beta_i\ge0$, $\bar u_i>0$, $\bar u_i(-B_i/\bar u_i+\beta_i)=0$;
--   2. $E_j/\bar d_j-\alpha_j\ge0$, $\bar d_j>0$, $\bar d_j(E_j/\bar d_j-\alpha_j)=0$;
--   3. $-\beta_i\,\partial u_i(\bar x_i)/\partial x_{i\ell}+p_\ell\ge0$, $\bar x_{i\ell}\ge0$, with complementary slackness;
--   4. $\alpha_j\,\partial d_j(\bar y_j)/\partial y_{j\ell}-p_\ell\ge0$, $\bar y_{j\ell}\ge0$, with complementary slackness;
--   5. $u_i(\bar x_i)-\bar u_i\ge0$, $\beta_i\ge0$, $\beta_i(u_i(\bar x_i)-\bar u_i)=0$;
--   6. $\bar d_j-d_j(\bar y_j)\ge0$, $\alpha_j\ge0$, $\alpha_j(\bar d_j-d_j(\bar y_j))=0$;
--   7. $\sum_j\bar y_{j\ell}-\sum_i\bar x_{i\ell}\ge0$, $p_\ell\ge0$, $p_\ell(\sum_j\bar y_{j\ell}-\sum_i\bar x_{i\ell})=0$.
--
--   A function is **1-homogeneous** if $f(tz)=tf(z)$ for $z\in\mathbb R^k_+$, $t>0$.
--
--   **Formalization Note** The conditions are transcribed verbatim from p. 29; no constraint qualification enters. $\partial f(z)/\partial z_\ell$ is the Fréchet derivative of $f$ at $z$ applied to the unit vector $e_\ell$ (`partialAt`).
-- source:
--   Chaudhury, Kroer, Mehta, Nan and Yang, Competitive Equilibrium in Labor Economies through the Lens of Goods and Chores Fisher Markets, arXiv:2606.15060v1, p. 10, (Primal EG); p. 29, proof of Theorem 1

import Mathlib
import Definitions.hex_97.hex_d1.Def_LaborFisherCE_Market

/-!
# (Primal EG) and its KKT points

Chaudhury, Kroer, Mehta, Nan and Yang, arXiv:2606.15060v1, Section 3 (p. 10) and the proof of
Theorem 1 (Appendix C.1, p. 29).

(Primal EG): infimum over `u, d > 0`, `x, y ≥ 0` of `−Σ_i B_i log u_i + Σ_j E_j log d_j`
subject to `u_i ≤ u_i(x_i)`, `d_j(y_j) ≤ d_j`, `Σ_i x_iℓ ≤ Σ_j y_jℓ`.

A KKT point is `(ū, d̄, x̄, ȳ)` with multipliers `β̄` (first constraint family), `ᾱ` (second)
and `p̄` (third) satisfying the seven conditions printed on p. 29, transcribed verbatim as a
predicate; no constraint qualification is involved. The partial derivatives
`∂u_i(x̄_i)/∂x_iℓ`, `∂d_j(ȳ_j)/∂y_jℓ` are the Fréchet derivative in direction `e_ℓ`
(`partialAt`); Theorem 1 assumes the (dis)utilities continuously differentiable, so they exist
at every bundle, including bundles on the boundary of `ℝ^k_+`.
-/

namespace LaborFisherCE

open Finset

/-- The partial derivative `∂f(z)/∂z_ℓ`, the Fréchet derivative of `f` at `z` applied to the
unit vector `e_ℓ`. -/
noncomputable def partialAt {k : ℕ} (f : (Fin k → ℝ) → ℝ) (z : Fin k → ℝ) (ℓ : Fin k) : ℝ :=
  fderiv ℝ f z (Pi.single ℓ 1)

/-- `f` is 1-homogeneous on `ℝ^k_+`: `f(t z) = t f(z)` for every `z ≥ 0` and `t > 0`. -/
def IsOneHomogeneous {k : ℕ} (f : (Fin k → ℝ) → ℝ) : Prop :=
  ∀ z ∈ orthant k, ∀ t : ℝ, 0 < t → f (t • z) = t * f z

/-- The seven KKT conditions of (Primal EG) (proof of Theorem 1, p. 29) at `(ub, db, x, y)`
with multipliers `β` (for `u_i ≤ u_i(x_i)`), `α` (for `d_j(y_j) ≤ d_j`) and `p` (for
`Σ_i x_iℓ ≤ Σ_j y_jℓ`). -/
def Market.PrimalEGKKT {n m k : ℕ} (M : Market n m k) (ub : Fin n → ℝ) (db : Fin m → ℝ)
    (x : Fin n → Fin k → ℝ) (y : Fin m → Fin k → ℝ) (β : Fin n → ℝ) (α : Fin m → ℝ)
    (p : Fin k → ℝ) : Prop :=
  -- 1.
  (∀ i, 0 ≤ -M.B i / ub i + β i ∧ 0 < ub i ∧ ub i * (-M.B i / ub i + β i) = 0) ∧
  -- 2.
  (∀ j, 0 ≤ M.E j / db j - α j ∧ 0 < db j ∧ db j * (M.E j / db j - α j) = 0) ∧
  -- 3.
  (∀ i ℓ, 0 ≤ -β i * partialAt (M.u i) (x i) ℓ + p ℓ ∧ 0 ≤ x i ℓ ∧
      x i ℓ * (-β i * partialAt (M.u i) (x i) ℓ + p ℓ) = 0) ∧
  -- 4.
  (∀ j ℓ, 0 ≤ α j * partialAt (M.d j) (y j) ℓ - p ℓ ∧ 0 ≤ y j ℓ ∧
      y j ℓ * (α j * partialAt (M.d j) (y j) ℓ - p ℓ) = 0) ∧
  -- 5.
  (∀ i, 0 ≤ M.u i (x i) - ub i ∧ 0 ≤ β i ∧ β i * (M.u i (x i) - ub i) = 0) ∧
  -- 6.
  (∀ j, 0 ≤ db j - M.d j (y j) ∧ 0 ≤ α j ∧ α j * (db j - M.d j (y j)) = 0) ∧
  -- 7.
  (∀ ℓ, 0 ≤ ∑ j, y j ℓ - ∑ i, x i ℓ ∧ 0 ≤ p ℓ ∧ p ℓ * (∑ j, y j ℓ - ∑ i, x i ℓ) = 0)

end LaborFisherCE


