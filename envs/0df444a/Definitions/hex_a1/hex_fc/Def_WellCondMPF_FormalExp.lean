-- Prove2me | Definitions.hex_a1.hex_fc.Def_WellCondMPF_FormalExp
-- name    : WellCondMPF_FormalExp
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:35:46.745761+00:00
-- url     : https://prove2.me/theorems/a1fce8c8-6c80-58b8-888d-d32658178976
-- title:
--   Formal setting of Theorem 3: product formulas as power series in $\Delta$, order $\alpha$, system (A2), nested commutators of depth $\beta$
-- statement:
--   Let $h_1,\dots,h_N$ be elements of a complex algebra $A$ and $H=\sum_jh_j$. Functions of the step $\Delta$ are formal power series in $\Delta$ over $A$, with $e^{\Delta x}=\sum_n x^n\Delta^n/n!$.
--
--   * A **product formula** is a finite list $(j_1,c_1),\dots,(j_L,c_L)$ of indices and real coefficients; it stands for $U(\Delta)=\prod_{l=1}^L e^{-ic_l\Delta h_{j_l}}$ (first factor leftmost). $U(\Delta/k)$ divides the $\Delta^n$ coefficient by $k^n$.
--   * $U$ has **order $\alpha$** when $U(\Delta)e^{i\Delta H}-I=O(\Delta^{\alpha+1})$, i.e. its $\Delta^n$ coefficients vanish for $1\le n\le\alpha$ (proof of Theorem 3).
--   * $(\vec k,\vec a)$ is an **order-$2m$ multiproduct formula on $U$** when the $k_j$ are positive integers, $\sum_ja_j=1$ and $\sum_ja_jk_j^{-e}=0$ for $e=\alpha,\alpha+2,\dots,2m-2$ (system (A2)); it stands for $U_{\vec k}(\Delta)=\sum_ja_jU(\Delta/k_j)^{k_j}$ (Eq. (A1)).
--   * The **left-nested commutator** of depth $\beta$ of indices $j_\beta,\dots,j_1$ is $[h_{j_\beta},[\cdots,[h_{j_2},h_{j_1}]\cdots]]$ (for $\beta=1$ it is $h_{j_1}$). For $\alpha\in\mathbb N$, $\mathcal C_\alpha$ is the set of products $c_1\cdots c_p$, $p\ge1$, of left-nested commutators each of depth $\beta>\alpha$.
--
--   **Formalization Note** The paper works with operator-valued analytic functions of $\Delta$; for matrices their Taylor coefficients are the coefficients of these formal series. $A$ is arbitrary (the free algebra on $N$ generators and the $d\times d$ complex matrices are instances). The base product formula need not be symmetric and $\alpha$ is any natural number. The empty list of indices gives the commutator $0$ (it never has depth $>\alpha$).
-- source:
--   Low, Kliuchnikov, Wiebe, Well-conditioned multiproduct Hamiltonian simulation, arXiv:1907.11679v2, Theorem 3 and its proof, p. 5; Appendix A, Eqs. (A1)-(A2), p. 6

import Mathlib

set_option autoImplicit false

/-!
# Formal setting of Theorem 3: product formulas as power series, order `α`, nested commutators

G. H. Low, V. Kliuchnikov, N. Wiebe, *Well-conditioned multiproduct Hamiltonian simulation*,
arXiv:1907.11679v2, Theorem 3 and its proof, p. 5, and Appendix A, Eqs. (A1)-(A2), p. 6.

The Hamiltonian terms `h_1, …, h_N` are elements of an arbitrary complex algebra `A` (the free
algebra on `N` generators and the `d × d` complex matrices are instances). Functions of the step
`Δ` are formal power series in `Δ` with coefficients in `A`:
* `fexp x = exp(Δ x) = Σ_n x^n Δ^n / n!`;
* a product formula is a finite list of pairs `(j_l, c_l)` (an index and a real coefficient) and
  stands for `U(Δ) = Π_l e^{−i c_l Δ h_{j_l}}` (first pair leftmost);
* `rescaleInv k f` is `f(Δ/k)` (the `Δ^n` coefficient is divided by `k^n`);
* `U` has order `α` when `U(Δ) e^{iΔH} − I = O(Δ^{α+1})`, i.e. its coefficients `1, …, α`
  vanish (proof of Theorem 3, p. 5);
* `U_k(Δ) = Σ_j a_j U(Δ/k_j)^{k_j}` (Eq. (A1)), whose data solve system (A2);
* `nestedComm h [j_β, …, j_2, j_1] = [h_{j_β}, [⋯, [h_{j_2}, h_{j_1}]⋯]]` (depth `β`).
-/

noncomputable section

open Complex

namespace WellCondMPF

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- The formal exponential `exp(Δ x) = Σ_n (1/n!) x^n Δ^n` as a power series in `Δ`. -/
def fexp (x : A) : PowerSeries A :=
  PowerSeries.mk fun n => ((n.factorial : ℂ)⁻¹) • x ^ n

/-- `f(Δ/k)`: the power series whose `Δ^n` coefficient is `k^{−n}` times that of `f`. -/
def rescaleInv (k : ℕ) (f : PowerSeries A) : PowerSeries A :=
  PowerSeries.mk fun n => (((k : ℂ) ^ n)⁻¹) • PowerSeries.coeff n f

/-- The product formula `U(Δ) = Π_l e^{−i c_l Δ h_{j_l}}` of the list `P = [(j_1, c_1), …]`
(first factor leftmost), as a power series in `Δ`. -/
def pfSeries {N : ℕ} (h : Fin N → A) (P : List (Fin N × ℝ)) : PowerSeries A :=
  (P.map fun p => fexp ((-((p.2 : ℂ) * I)) • h p.1)).prod

/-- The error series `U(Δ) e^{iΔH} − I`, with `H = Σ_j h_j`. -/
def errSeries {N : ℕ} (h : Fin N → A) (U : PowerSeries A) : PowerSeries A :=
  U * fexp (I • ∑ j, h j) - 1

/-- `P` is an order-`α` product formula: `U(Δ) e^{iΔH} − I = O(Δ^{α+1})`, i.e. the `Δ^n`
coefficients of the error vanish for `1 ≤ n ≤ α` (arXiv:1907.11679v2, proof of Theorem 3, p. 5;
Appendix A, p. 6). -/
def IsOrder {N : ℕ} (h : Fin N → A) (α : ℕ) (P : List (Fin N × ℝ)) : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ α → PowerSeries.coeff n (errSeries h (pfSeries h P)) = 0

/-- `(k, a)` is an order-`2m` multiproduct formula on an order-`α` base sequence
(arXiv:1907.11679v2, Eq. (A2), p. 6): positive integer exponents, `Σ_j a_j = 1`, and
`Σ_j a_j k_j^{−e} = 0` for `e = α, α+2, …, 2m−2`. -/
def IsMPFAlpha (α m : ℕ) {M : ℕ} (k : Fin M → ℕ) (a : Fin M → ℝ) : Prop :=
  (∀ j, 1 ≤ k j) ∧ ∑ j, a j = 1 ∧
    ∀ e : ℕ, α ≤ e → e + 2 ≤ 2 * m → Even (e - α) → ∑ j, a j * (((k j : ℝ)) ^ e)⁻¹ = 0

/-- The multiproduct formula `U_k(Δ) = Σ_j a_j U(Δ/k_j)^{k_j}` on the base product formula `P`
(arXiv:1907.11679v2, Eq. (A1), p. 6), as a power series in `Δ`. -/
def mpfSeries {N M : ℕ} (h : Fin N → A) (P : List (Fin N × ℝ)) (k : Fin M → ℕ)
    (a : Fin M → ℝ) : PowerSeries A :=
  ∑ j, ((a j : ℂ)) • (rescaleInv (k j) (pfSeries h P)) ^ (k j)

/-- The left-nested commutator `[h_{j_β}, [⋯, [h_{j_2}, h_{j_1}]⋯]]` of the list
`[j_β, …, j_2, j_1]` (depth `β` = the length of the list; a one-element list gives `h_{j_1}`,
the empty list gives `0`). -/
def nestedComm {N : ℕ} (h : Fin N → A) : List (Fin N) → A
  | [] => 0
  | [j] => h j
  | j :: l => h j * nestedComm h l - nestedComm h l * h j

/-- The products `c_1 ⋯ c_p` (`p ≥ 1`) of left-nested commutators `c_i` of the `h_j`, each of
depth `β > α` (arXiv:1907.11679v2, Theorem 3, p. 5). -/
def commProducts {N : ℕ} (h : Fin N → A) (α : ℕ) : Set A :=
  {x | ∃ L : List (List (Fin N)), L ≠ [] ∧ (∀ l ∈ L, α < l.length) ∧
    x = (L.map (nestedComm h)).prod}

end WellCondMPF


