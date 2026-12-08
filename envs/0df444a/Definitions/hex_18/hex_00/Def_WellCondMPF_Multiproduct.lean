-- Prove2me | Definitions.hex_18.hex_00.Def_WellCondMPF_Multiproduct
-- name    : WellCondMPF_Multiproduct
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:36:08.35031+00:00
-- url     : https://prove2.me/theorems/18001694-b777-542a-ae43-9cdcc78cbf16
-- title:
--   Multiproduct formulas $U_{\vec k}(\Delta)=\sum_j a_jU_2(\Delta/k_j)^{k_j}$, the order-$2m$ system (4), $\|\vec a\|_1$, $\|\vec k\|_1$, the coefficients (5)
-- statement:
--   A **multiproduct formula** is given by exponents $k_1,\dots,k_M$ and real coefficients $a_1,\dots,a_M$; it is the operator
--
--   $$U_{\vec k}(\Delta)=\sum_{j=1}^M a_j\,U_2(\Delta/k_j)^{k_j}\qquad\text{(Eq. (3))}.$$
--
--   For real nodes $x_1,\dots,x_M$ and $m\in\mathbb N$, $a$ **solves system (4)** when $\sum_j a_j x_j^{-2l}=1$ for $l=0$ and $=0$ for $1\le l\le m-1$; these are the $m$ rows of $V_{m,M}(\vec x^{-2})\vec a=\hat e_1$. The pair $(\vec k,\vec a)$ is an **order-$2m$ multiproduct formula** when every $k_j$ is a positive integer and $\vec a$ solves system (4) for the nodes $k_j$. The **condition number** is $\|\vec a\|_1=\sum_j|a_j|$ and the **query cost** is $\|\vec k\|_1=\sum_j k_j$. For real nodes $k_1,\dots,k_m$ the Eq. (5) coefficient is $a_j=\prod_{q\ne j}k_j^2/(k_j^2-k_q^2)$.
--
--   **Formalization Note** "Order $2m$" is the linear system (4), as on p. 2 of the paper ("all lower order error terms may be canceled by choices of coefficients $a_j$ that solve" (4)); the operator guarantee is Eq. (14). No distinctness of the $k_j$ and no $M=m$ is built in. The row index $l$ runs over $0,\dots,m-1$ (the paper's $1,\dots,m$ shifted).
-- source:
--   Low, Kliuchnikov, Wiebe, Well-conditioned multiproduct Hamiltonian simulation, arXiv:1907.11679v2, Eqs. (3)-(5), p. 2

import Mathlib
import Definitions.hex_1b.hex_b7.Def_WellCondMPF_ProductFormula

set_option autoImplicit false

/-!
# Multiproduct formulas, their order conditions (4), the coefficients (5)

G. H. Low, V. Kliuchnikov, N. Wiebe, *Well-conditioned multiproduct Hamiltonian simulation*,
arXiv:1907.11679v2, Eqs. (3)-(5), p. 2.

A multiproduct formula is given by `M` positive integer exponents `k_1, …, k_M` and real
coefficients `a_1, …, a_M`; it is the operator `U_k(Δ) = Σ_j a_j U_2(Δ/k_j)^{k_j}` (Eq. (3)).
It has order `2m` when `(a, k)` solves the `m × M` Vandermonde system (4):
`Σ_j a_j k_j^{-2(l-1)} = δ_{l1}` for `l = 1, …, m`, written here with `l` shifted to `0, …, m-1`.
-/

noncomputable section

open Complex

namespace WellCondMPF

/-- The linear system (4) for real nodes `x_1, …, x_M`: `Σ_j a_j x_j^{-2l} = 1` for `l = 0`
and `= 0` for `1 ≤ l ≤ m-1` (the `m` rows of `V_{m,M}(x^{-2}) a = ê_1`,
arXiv:1907.11679v2, Eq. (4), p. 2). -/
def SolvesSystem4 (m : ℕ) {M : ℕ} (x : Fin M → ℝ) (a : Fin M → ℝ) : Prop :=
  ∀ l : ℕ, l < m → ∑ j, a j * ((x j) ^ (2 * l))⁻¹ = if l = 0 then 1 else 0

/-- `(k, a)` is an order-`2m` multiproduct formula (arXiv:1907.11679v2, Eqs. (3)-(4), p. 2):
the exponents `k_j` are positive integers and the coefficients `a_j` solve system (4). -/
def IsMPF (m : ℕ) {M : ℕ} (k : Fin M → ℕ) (a : Fin M → ℝ) : Prop :=
  (∀ j, 1 ≤ k j) ∧ SolvesSystem4 m (fun j => (k j : ℝ)) a

/-- The condition number `‖a‖_1 = Σ_j |a_j|` (arXiv:1907.11679v2, p. 2). -/
def condNum {M : ℕ} (a : Fin M → ℝ) : ℝ :=
  ∑ j, |a j|

/-- The number of `U_2` queries `‖k‖_1 = Σ_j k_j` (arXiv:1907.11679v2, p. 2). -/
def queryCost {M : ℕ} (k : Fin M → ℕ) : ℕ :=
  ∑ j, k j

/-- The multiproduct formula `U_k(Δ) = Σ_{j=1}^M a_j U_2(Δ/k_j)^{k_j}`
(arXiv:1907.11679v2, Eq. (3), p. 2). -/
def mpf {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {N M : ℕ}
    (h : Fin N → (E →L[ℂ] E)) (k : Fin M → ℕ) (a : Fin M → ℝ) (Δ : ℝ) : E →L[ℂ] E :=
  ∑ j, ((a j : ℂ)) • (U2 h (Δ / (k j : ℝ))) ^ (k j)

/-- The square-case coefficient of Eq. (5): `a_j = Π_{q ≠ j} k_j² / (k_j² − k_q²)` for real
nodes `k_1, …, k_m` (arXiv:1907.11679v2, Eq. (5), p. 2). -/
def eq5Coef {m : ℕ} (k : Fin m → ℝ) (j : Fin m) : ℝ :=
  ∏ q ∈ Finset.univ.erase j, k j ^ 2 / (k j ^ 2 - k q ^ 2)

end WellCondMPF


