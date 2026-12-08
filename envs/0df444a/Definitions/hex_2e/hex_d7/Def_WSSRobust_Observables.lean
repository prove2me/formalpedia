-- Prove2me | Definitions.hex_2e.hex_d7.Def_WSSRobust_Observables
-- name    : WSSRobust_Observables
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:39:59.763095+00:00
-- url     : https://prove2.me/theorems/2ed72ef2-9132-54b4-88e7-a5b5e198b151
-- title:
--   Outcome observables $O_f$, single-slot operators $h^f_i(R)$, spread, one-box variation $\Delta(f)$, partial traces, the quantum $W_1$ distance and the Lipschitz constant
-- statement:
--   For a real function $f$ on partitions of $n$ with at most $d$ parts:
--
--   - **One-box variation** (Definition 11, eq. (19)): $\Delta(f)=\max_{\mu\vdash n-1,\ \ell(\mu)\le d}\ \max_{j,j'\in\operatorname{add}(\mu)}|f(\mu+e_j)-f(\mu+e_{j'})|$. Here $\operatorname{add}(\mu)$ is the set of rows $j$ such that $\mu+e_j$ is a partition with at most $d$ parts, and $\Delta(f)=0$ if there is no such pair.
--   - **Outcome observable** $O_f=\sum_\lambda f(\lambda)\Pi_\lambda$ (eq. (15)).
--   - $R\otimes_i\sigma$ places $\sigma$ in register $i$ and $R$ on the other $n-1$ registers. $\operatorname{Tr}_{\ne i}$ is the partial trace over all registers but $i$, and $\operatorname{Tr}_i$ the partial trace over register $i$.
--   - **Single-slot operator** $h^f_i(R)=\operatorname{Tr}_{\ne i}[O_f(R\otimes_i\mathbb 1)]$ (eq. (16)).
--   - $\operatorname{spread}(h)=h_{\max}-h_{\min}$ for Hermitian $h$ (§4.2).
--   - The reduced state on a set $S$ of registers, and $\rho^{\otimes S}$.
--   - **Quantum $W_1$ distance** (Definition 25, eq. (34)): $\|\omega-\omega'\|_{W_1}=\min\{\sum_{i=1}^nc_i: c_i\ge0,\ \omega-\omega'=\sum_ic_i(\tau^{(i)}-\eta^{(i)}),\ \tau^{(i)},\eta^{(i)}\text{ states with }\operatorname{Tr}_i\tau^{(i)}=\operatorname{Tr}_i\eta^{(i)}\}$.
--   - **Lipschitz constant** (Definition 27, eq. (35)): $\partial_iH=2\min\{\|H-H'\|_{\rm op}: H'\text{ acts trivially on register }i\}$ and $\|H\|_L=\max_i\partial_iH$.
--
--   **Formalization Note** A pair $\mu+e_j,\mu+e_{j'}$ is encoded as two partitions of $n$ (at most $d$ rows) that contain a common diagram with $n-1$ boxes. This is exactly the paper's add$(\mu)$, and $\Delta$ is a real supremum over a finite type. The other registers are indexed by the subtype $\{j\ne i\}$. An operator acting trivially on register $i$ is $X\otimes_i\mathbb 1$. $W_1$ and $\partial_i$ are real infima. For two states the $W_1$ set is nonempty and nonnegative, and both minima are attained, so the infima equal the paper's minima. `spread` is $0$ for a non-Hermitian matrix; only Hermitian arguments occur. $\|\cdot\|_{\rm op}$ is Mathlib's $\ell^2$ operator norm.
-- source:
--   Visnevskyi and Mančinska, arXiv:2610.03582v3, §2.1 (p. 7), Definition 9 (p. 10), §4.2 (p. 10), Definition 11 (p. 11), Definition 25 (p. 15), Definition 27 (p. 16)

import Mathlib
import Definitions.hex_80.hex_07.Def_WSSRobust_Basic

noncomputable section

open scoped Matrix

/-!
# Outcome observables, single-slot operators, one-box variation, W1 and the Lipschitz constant

Visnevskyi–Mančinska, arXiv:2610.03582v3, §2.1 (p. 7: add(µ)), Definition 9 (p. 10, eqs. (15),
(16)), §4.2 (p. 10: spread), Definition 11 (p. 11, eq. (19)), Definition 25 (p. 15, eq. (34)),
Definition 27 (p. 16, eq. (35)); register-local operations used in Corollary 32 (p. 17) and
Definition 36 (p. 18).

Register `i : Fin n` of `(ℂ^d)^{⊗n}`; the other `n − 1` registers are indexed by the subtype
`{j // j ≠ i}`, so an operator "on the remaining registers" is a matrix indexed by
`{j // j ≠ i} → Fin d`.
-/

namespace WSSRobust

open QAlgorithms QAlgorithms.Schur

variable {d n : ℕ}

/-- Definition 11, p. 11, eq. (19): the one-box variation
`∆(f) = max_{µ ⊢ n−1, ℓ(µ) ≤ d} max_{j, j' ∈ add(µ)} |f(µ + e_j) − f(µ + e_{j'})|`.
A pair `λ, λ'` of partitions of `n` with at most `d` parts is of the form `µ + e_j, µ + e_{j'}`
with `j, j' ∈ add(µ)` exactly when both contain a common diagram `µ` with `n − 1` boxes (and at
most `d` rows); `∆(f)` is the maximum of `|f λ − f λ'|` over such pairs (a real supremum over a
finite type; `0` if there is no pair). -/
def oneBoxVariation (f : Partition d n → ℝ) : ℝ :=
  ⨆ p : {p : Partition d n × Partition d n //
      ∃ μ : Partition d (n - 1), μ.val ≤ p.1.val ∧ μ.val ≤ p.2.val},
    |f p.1.1 - f p.1.2|

/-- Definition 9, p. 10, eq. (15): the outcome observable `O_f = Σ_λ f(λ) Π_λ`. -/
def outcomeObservable (f : Partition d n → ℝ) : Op d n :=
  ∑ lam, (f lam : ℂ) • isotypicProjector lam

/-- The configuration of all `n` registers with `a` in register `i` and `y` on the others. -/
def splitAt (i : Fin n) (a : Fin d) (y : {j : Fin n // j ≠ i} → Fin d) : Fin n → Fin d :=
  fun j => if h : j = i then a else y ⟨j, h⟩

/-- The configuration of the registers other than `i`. -/
def restrictOthers (i : Fin n) (x : Fin n → Fin d) : {j : Fin n // j ≠ i} → Fin d :=
  fun j => x j.1

/-- Definition 9, p. 10: `R ⊗_i σ`, the operator with `σ` in register `i` and `R` on the other
`n − 1` registers. -/
def insertAt (i : Fin n) (R : Matrix ({j : Fin n // j ≠ i} → Fin d)
    ({j : Fin n // j ≠ i} → Fin d) ℂ) (σ : Matrix (Fin d) (Fin d) ℂ) : Op d n :=
  Matrix.of fun x y => R (restrictOthers i x) (restrictOthers i y) * σ (x i) (y i)

/-- `Tr_{≠i}[ω]`, the reduced operator of register `i` (partial trace over all other registers;
Definition 9, p. 10, and Definition 36, p. 18). -/
def marginal (i : Fin n) (ω : Op d n) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun a b => ∑ y : {j : Fin n // j ≠ i} → Fin d, ω (splitAt i a y) (splitAt i b y)

/-- `Tr_i[ω]`, the partial trace over register `i` (Definition 25, p. 15), an operator on the
other `n − 1` registers. -/
def traceOut (i : Fin n) (ω : Op d n) :
    Matrix ({j : Fin n // j ≠ i} → Fin d) ({j : Fin n // j ≠ i} → Fin d) ℂ :=
  Matrix.of fun y y' => ∑ a : Fin d, ω (splitAt i a y) (splitAt i a y')

/-- Definition 9, p. 10, eq. (16): the single-slot operator
`h^f_i(R) = Tr_{≠i}[O_f (R ⊗_i 1)]`, characterised by `Tr[σ h] = Tr[O_f (R ⊗_i σ)]`. -/
def singleSlot (f : Partition d n → ℝ) (i : Fin n)
    (R : Matrix ({j : Fin n // j ≠ i} → Fin d) ({j : Fin n // j ≠ i} → Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  marginal i (outcomeObservable f * insertAt i R 1)

/-- §4.2, p. 10: `spread(h) = h_max − h_min`, the largest minus the smallest eigenvalue of a
Hermitian `h` (`0` for a non-Hermitian matrix or on an empty index type). -/
def spread {ι : Type*} [Fintype ι] [DecidableEq ι] (h : Matrix ι ι ℂ) : ℝ :=
  if hh : h.IsHermitian then (⨆ i, hh.eigenvalues i) - (⨅ i, hh.eigenvalues i) else 0

/-- The configuration of all `n` registers with `x` on the registers in `S` and `z` on the others. -/
def merge (S : Finset (Fin n)) (x : {j : Fin n // j ∈ S} → Fin d)
    (z : {j : Fin n // j ∉ S} → Fin d) : Fin n → Fin d :=
  fun j => if h : j ∈ S then x ⟨j, h⟩ else z ⟨j, h⟩

/-- The reduced state of `ω` on the registers in `S` (partial trace over the others;
Corollary 32(ii), p. 17). -/
def marginalOn (S : Finset (Fin n)) (ω : Op d n) :
    Matrix ({j : Fin n // j ∈ S} → Fin d) ({j : Fin n // j ∈ S} → Fin d) ℂ :=
  Matrix.of fun x y => ∑ z : {j : Fin n // j ∉ S} → Fin d, ω (merge S x z) (merge S y z)

/-- `ρ^{⊗S}`, the tensor power of `ρ` on the registers in `S`. -/
def powerOn (S : Finset (Fin n)) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    Matrix ({j : Fin n // j ∈ S} → Fin d) ({j : Fin n // j ∈ S} → Fin d) ℂ :=
  Matrix.of fun x y => ∏ j : {j : Fin n // j ∈ S}, ρ (x j) (y j)

/-- Definition 25, p. 15, eq. (34): the quantum Wasserstein distance of order one,
`‖ω − ω'‖_{W1} = min{Σ_i c_i : c_i ≥ 0, ω − ω' = Σ_{i=1}^n c_i (τ^{(i)} − η^{(i)}),
τ^{(i)}, η^{(i)} states with Tr_i τ^{(i)} = Tr_i η^{(i)}}` (a real infimum; for two states the
set is nonempty and bounded below by `0`, and the minimum is attained). -/
def w1Dist (ω ω' : Op d n) : ℝ :=
  sInf {c : ℝ | ∃ (cs : Fin n → ℝ) (τ η : Fin n → Op d n),
    (∀ i, 0 ≤ cs i) ∧ (∀ i, IsDensityMatrix (τ i) ∧ IsDensityMatrix (η i)) ∧
    (∀ i, traceOut i (τ i) = traceOut i (η i)) ∧
    ω - ω' = ∑ i, (cs i : ℂ) • (τ i - η i) ∧ c = ∑ i, cs i}

section opNorm
open scoped Matrix.Norms.L2Operator

/-- The operator norm `‖H‖_op` (largest singular value; Mathlib's `ℓ²` operator norm on
matrices). -/
def opNorm {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) : ℝ := ‖H‖

end opNorm

/-- Definition 27, p. 16, eq. (35): the dependence of `H` on register `i`,
`∂_i H = 2 min{‖H − H'‖_op : H' acts trivially on register i}`; an operator acting trivially on
register `i` is `X ⊗_i 1` for an operator `X` on the other registers (a real infimum, attained). -/
def registerDependence (i : Fin n) (H : Op d n) : ℝ :=
  2 * ⨅ X : Matrix ({j : Fin n // j ≠ i} → Fin d) ({j : Fin n // j ≠ i} → Fin d) ℂ,
    opNorm (H - insertAt i X 1)

/-- Definition 27, p. 16: the quantum Lipschitz constant `‖H‖_L = max_{i ∈ [n]} ∂_i H`. -/
def lipschitzNorm (H : Op d n) : ℝ := ⨆ i : Fin n, registerDependence i H

/-- Sanity check: `splitAt` puts `a` in register `i`. -/
example (i : Fin n) (a : Fin d) (y : {j : Fin n // j ≠ i} → Fin d) : splitAt i a y i = a := by
  simp [splitAt]

end WSSRobust


