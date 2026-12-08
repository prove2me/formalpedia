-- Prove2me | Definitions.hex_0e.hex_03.Def_DCPSim_PhasePoly
-- name    : DCPSim_PhasePoly
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:56:02.294415+00:00
-- url     : https://prove2.me/theorems/0e031b68-027f-57b0-87c1-e17110eac31e
-- title:
--   Third-order, Clifford and $k$th-order phase polynomials; discrete derivatives
-- statement:
--   Predicates on functions (existence of coefficients), so that restrictions and equalities of functions make sense.
--
--   * Third-order phase polynomial (Definition 2): $p(x)=d+\sum_ia_ix_i+2\sum_{i<j}b_{ij}x_ix_j+4\sum_{i<j<k}c_{ijk}x_ix_jx_k \pmod 8$, $d,a_i\in\mathbb Z_8$, $b_{ij}\in\mathbb Z_4$, $c_{ijk}\in\mathbb Z_2$.
--   * Clifford phase polynomial (Definition 3, (A.7)): $d(x)=d_0+2\sum_i\alpha_ix_i+4\sum_{i<j}\beta_{ij}x_ix_j\pmod 8$, $d_0\in\mathbb Z_8$, $\alpha_i\in\mathbb Z_4$, $\beta_{ij}\in\mathbb F_2$; its parity form (A.8) $d_0+2\sum_{u\ne0}b_u\langle u,x\rangle$.
--   * $k$th-order phase polynomial $q:\mathbb F_2^n\to\mathbb Z_{2^k}$: the weighted form (A.1) $c_\emptyset+\sum_{\emptyset\ne A\subseteq[n],|A|\le k}2^{|A|-1}c_Ax_A$, and the parity-sum form (A.2) $a_0+\sum_{u\ne0}a_u\langle u,x\rangle$.
--   * The discrete derivative $\Delta_vf(x)=f(x\oplus v)-f(x)$ (Definition 7) and iterated derivatives $\Delta_{v_1}\cdots\Delta_{v_s}f$.
--
--   **Formalization Note** Bits $x_i\in\mathbb F_2$ are read as $0,1$ in $\mathbb Z_m$; a product $2b$ with $b\in\mathbb Z_4$ is computed in $\mathbb Z_8$ from the representative of $b$ in $\{0,\dots,3\}$ (well defined). The $k$th-order class is defined by (A.1); Theorem A.1 states its equivalence with (A.2).
-- source:
--   Cercelescu, Koch, Pesah, Polynomial-time simulation of non-Clifford quantum error correction, arXiv:2610.06811v1, Definitions 2, 3, 7, pp. 4, 6; Appendix A, Eqs. (A.1)-(A.2), (A.7)-(A.8), pp. 24-25

import Mathlib
import Definitions.hex_be.hex_a0.Def_DCPSim_Basic

namespace DCPSim

/-!
# Phase polynomials and discrete derivatives

arXiv:2610.06811v1, Definitions 2, 3, 7 (pp. 4, 6) and Appendix A (pp. 24–25).

* `bitCast b ∈ {0, 1} ⊆ ℤ_m` is the bit `b ∈ 𝔽₂` read as an integer modulo `m`;
  `monoA A x = x_A = ∏_{i ∈ A} xᵢ`.
* `IsWeightedPP k q`: `q : 𝔽₂ⁿ → ℤ_{2^k}` has the weighted form (A.1)
  `q(x) = c_∅ + ∑_{∅ ≠ A ⊆ [n], |A| ≤ k} 2^{|A|−1} c_A x_A (mod 2^k)` with `c_A ∈ ℤ_{2^k}`.
* `IsParityPP k q`: the parity-sum form (A.2) `q(x) = a₀ + ∑_{u ≠ 0} a_u ⟨u, x⟩ (mod 2^k)`.
* `IsPhasePolyK k q`: a `k`th-order phase polynomial (Appendix A, after Theorem A.1); the
  weighted form is taken as the definition (Theorem A.1 shows it is equivalent to (A.2)).
* `IsThirdOrderPP p` (Definition 2): `p(x) = d + ∑ aᵢxᵢ + 2∑_{i<j} b_{ij}xᵢxⱼ +
  4∑_{i<j<k} c_{ijk}xᵢxⱼx_k (mod 8)`, `d, aᵢ ∈ ℤ₈`, `b_{ij} ∈ ℤ₄`, `c_{ijk} ∈ ℤ₂`.
* `IsCliffordPP d` (Definition 3, (A.7)): `d(x) = d₀ + 2∑ αᵢxᵢ + 4∑_{i<j} β_{ij}xᵢxⱼ (mod 8)`,
  `d₀ ∈ ℤ₈`, `αᵢ ∈ ℤ₄`, `β_{ij} ∈ 𝔽₂`.
* `IsCliffordParityForm d` ((A.8)): `d(x) = d₀ + 2∑_{u ≠ 0} b_u⟨u, x⟩ (mod 8)`, `b_u ∈ ℤ₄`.
* `dderiv v f` (Definition 7): `Δ_v f(x) = f(x ⊕ v) − f(x)`; `iterDeriv [v₁,…,v_s] f =
  Δ_{v₁}⋯Δ_{v_s} f`.

Products such as `2 b` with `b ∈ ℤ₄` are evaluated in `ℤ₈` through the representative
`b.val ∈ {0,…,3}`; `2b mod 8` depends only on `b mod 4`, so this is the source's convention.
-/

variable {n : ℕ}

/-- The bit `b ∈ 𝔽₂` read as `0` or `1` in `ℤ_m`. -/
def bitCast {m : ℕ} (b : ZMod 2) : ZMod m := (b.val : ZMod m)

/-- The monomial `x_A = ∏_{i ∈ A} xᵢ ∈ {0,1} ⊆ ℤ_m`. -/
def monoA {m : ℕ} (A : Finset (Fin n)) (x : Bits n) : ZMod m := ∏ i ∈ A, bitCast (x i)

/-- The weighted form (A.1) of a `k`th-order phase polynomial. -/
def IsWeightedPP (k : ℕ) (q : Bits n → ZMod (2 ^ k)) : Prop :=
  ∃ c : Finset (Fin n) → ZMod (2 ^ k), ∀ x, q x = c ∅ +
    ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A ≠ ∅ ∧ A.card ≤ k),
      (2 : ZMod (2 ^ k)) ^ (A.card - 1) * c A * monoA A x

/-- The parity-sum form (A.2). -/
def IsParityPP (k : ℕ) (q : Bits n → ZMod (2 ^ k)) : Prop :=
  ∃ (a₀ : ZMod (2 ^ k)) (a : Bits n → ZMod (2 ^ k)), ∀ x, q x = a₀ +
    ∑ u ∈ Finset.univ.filter (fun u : Bits n => u ≠ 0), a u * bitCast (dot u x)

/-- A `k`th-order phase polynomial `𝔽₂ⁿ → ℤ_{2^k}` (Appendix A). -/
def IsPhasePolyK (k : ℕ) (q : Bits n → ZMod (2 ^ k)) : Prop := IsWeightedPP k q

/-- A third-order phase polynomial (Definition 2). -/
def IsThirdOrderPP (p : Bits n → ZMod 8) : Prop :=
  ∃ (d : ZMod 8) (a : Fin n → ZMod 8) (b : Fin n → Fin n → ZMod 4)
    (c : Fin n → Fin n → Fin n → ZMod 2), ∀ x, p x =
      d + ∑ i, a i * bitCast (x i) +
      2 * ∑ i, ∑ j, (if i < j then ((b i j).val : ZMod 8) * bitCast (x i) * bitCast (x j) else 0) +
      4 * ∑ i, ∑ j, ∑ l, (if i < j ∧ j < l then
          ((c i j l).val : ZMod 8) * bitCast (x i) * bitCast (x j) * bitCast (x l) else 0)

/-- A Clifford phase polynomial (Definition 3, form (A.7)). -/
def IsCliffordPP (d : Bits n → ZMod 8) : Prop :=
  ∃ (d₀ : ZMod 8) (α : Fin n → ZMod 4) (β : Fin n → Fin n → ZMod 2), ∀ x, d x =
    d₀ + 2 * ∑ i, ((α i).val : ZMod 8) * bitCast (x i) +
    4 * ∑ i, ∑ j, (if i < j then ((β i j).val : ZMod 8) * bitCast (x i) * bitCast (x j) else 0)

/-- The parity form (A.8) of a Clifford phase polynomial. -/
def IsCliffordParityForm (d : Bits n → ZMod 8) : Prop :=
  ∃ (d₀ : ZMod 8) (b : Bits n → ZMod 4), ∀ x, d x =
    d₀ + 2 * ∑ u ∈ Finset.univ.filter (fun u : Bits n => u ≠ 0),
      ((b u).val : ZMod 8) * bitCast (dot u x)

/-- The discrete derivative `Δ_v f(x) = f(x ⊕ v) − f(x)` (Definition 7). -/
def dderiv {R : Type*} [AddCommGroup R] (v : Bits n) (f : Bits n → R) : Bits n → R :=
  fun x => f (x + v) - f x

/-- The iterated derivative `Δ_{v₁} ⋯ Δ_{v_s} f`. -/
def iterDeriv {R : Type*} [AddCommGroup R] (vs : List (Bits n)) (f : Bits n → R) : Bits n → R :=
  vs.foldr dderiv f

end DCPSim


