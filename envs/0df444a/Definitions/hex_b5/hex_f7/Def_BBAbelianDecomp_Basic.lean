-- Prove2me | Definitions.hex_b5.hex_f7.Def_BBAbelianDecomp_Basic
-- name    : BBAbelianDecomp_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:30:29.791512+00:00
-- url     : https://prove2.me/theorems/b5f7f26a-0879-5bc2-8b2b-635db8bd816b
-- title:
--   Section 2 conventions: Euclidean norm, Gaussian weight, total variation, torus distance, parameters, invariant-factor decompositions
-- statement:
--   Throughout, $G$ is a finite Abelian group written additively, $n$ is an integer size parameter with $|G|\le 2^n$, and $\log=\log_2$.
--
--   1. The **Euclidean norm** of $x\in\mathbb R^\iota$ is $\|x\|_2=(\sum_i x_i^2)^{1/2}$, and the **Gaussian weight** is $\rho_R(x)=\exp(-\pi\|x\|_2^2/R^2)$.
--   2. For two distributions $\mu,\nu$ on a finite set, given by their mass functions, the **total variation distance** is
--   $$\mathrm{TV}(\mu,\nu)=\tfrac12\sum_x|\mu(x)-\nu(x)|,$$
--   and $U(\alpha)$ is the uniform distribution on a finite set $\alpha$.
--   3. Write $\mathbb T=\mathbb R/\mathbb Z$. A class $v\in\mathbb T^\iota$ pairs with $t\in\mathbb Z^\iota$ as $\langle v,t\rangle=\sum_i t_iv_i \bmod 1$, and the **torus distance** of $x\in\mathbb R^\iota$ from $v$ is $\mathrm{dist}_{\mathbb T^\iota}(x,v)=\min_{a\in\mathbb Z^\iota}\|x-\tilde v-a\|_2$ for any lift $\tilde v$ of $v$.
--   4. The parameters of the algorithm are $d=\lceil\sqrt n\rceil+\lceil c\log_2 n\rceil$, $b=\lceil\sqrt n\rceil$, $R=e^{35m}$, $\ell=\lceil\log_2(2\sqrt m R)\rceil$, $D=2^\ell$ and $q=m+\lceil c\log_2 n\rceil$. A residue $k\in\{0,\dots,D-1\}$ represents the centered value $k-D/2\in\{-D/2,\dots,D/2-1\}$.
--   5. An **invariant-factor decomposition** of a subgroup $H\le G$ with cyclic generators consists of integers $2\le f_1\mid f_2\mid\cdots\mid f_r$ and elements $y_1,\dots,y_r\in H$ with $\mathrm{ord}(y_i)=f_i$ such that $x\mapsto\sum_i x_iy_i$ is a bijection $\prod_i\mathbb Z_{f_i}\to H$. The trivial group has the empty decomposition.
--   6. The **rank** $r(G)$ is the minimum number of elements that generate $G$.
--
--   These are the shared conventions of Sections 2, 3.1 and 4.1.1 of the paper.
--
--   **Formalization Note** The Euclidean norm is written out because Lean's default norm on `ι → ℝ` is the sup norm. The torus distance is an infimum over real lifts, which is attained.
-- source:
--   Luo, Li, Le Gall, Improved Quantum Algorithms for Black-Box Abelian Group Decomposition, arXiv:2609.36480v2, Section 2, pp. 8-10 (PDF 8-10); Section 3.1, p. 11; Section 4.1.1, pp. 13-14

import Mathlib

namespace BBAbelianDecomp

/-!
# Conventions of Section 2

Luo, Li, Le Gall, *Improved Quantum Algorithms for Black-Box Abelian Group Decomposition*,
arXiv:2609.36480v2, Section 2, pp. 8–10 (PDF 8–10), and the parameters of Sections 3.1 and 4.1.1,
pp. 11, 13–14 (PDF 11, 13–14).

* `l2 x` is the Euclidean norm `‖x‖₂` of a real vector (Lean's default norm on `ι → ℝ` is the sup
  norm, so the Euclidean norm is written out).
* `rho R x = exp(−π‖x‖₂²/R²)` is the Gaussian weight `ρ_R`.
* `tv μ ν = ½ Σ_x |μ x − ν x|` is the total variation distance of two distributions on a finite set
  (p. 10), for distributions given as real weight functions.
* `pairT v t = ⟨v, t⟩ mod 1` pairs a class `v ∈ 𝕋^ι` (`𝕋 = ℝ/ℤ`, Lean's `UnitAddCircle`) with an
  integer vector, and `distT x v = min_{a ∈ ℤ^ι} ‖x − v − a‖₂` is the distance on the torus (p. 10),
  computed as the infimum of `‖x − y‖₂` over the real lifts `y` of `v`.
* `log` is `log₂` (Section 2), and the parameters `d`, `b`, `R`, `ℓ`, `D`, `q` of Sections 3.1 and
  4.1.1 are written as functions of `n`, `m` and the constant `c`.
* `IsInvFactorDecompOf H f y` says that `2 ≤ f 1 ∣ f 2 ∣ ⋯ ∣ f r` and that `y` are cyclic generators
  realizing `H ≅ ∏ ℤ/f_i` through `x ↦ Σ x_i y_i` (Section 2.2, pp. 8–9); `r = 0` for `H = 0`.
* `minGens G` is the rank `r(G)`, the minimum number of generators.
-/

/-- The Euclidean norm `‖x‖₂ = (Σ_i x_i²)^{1/2}` of a real vector. -/
noncomputable def l2 {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  Real.sqrt (∑ i, x i ^ 2)

/-- The Gaussian weight `ρ_R(x) = exp(−π ‖x‖₂² / R²)` (Section 2.3, p. 10). -/
noncomputable def rho {ι : Type*} [Fintype ι] (R : ℝ) (x : ι → ℝ) : ℝ :=
  Real.exp (-Real.pi * (∑ i, x i ^ 2) / R ^ 2)

/-- Total variation distance `TV(μ, ν) = ½ Σ_x |μ(x) − ν(x)|` of two distributions on a finite set,
given by their probability mass functions (Section 2.3, p. 10). -/
noncomputable def tv {α : Type*} [Fintype α] (μ ν : α → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x, |μ x - ν x|

/-- The uniform distribution `U(α)` on a finite type, as a mass function. -/
noncomputable def unif (α : Type*) [Fintype α] : α → ℝ :=
  fun _ => 1 / (Fintype.card α : ℝ)

/-- The pairing `⟨v, t⟩ mod 1` of a class `v ∈ 𝕋^ι` with an integer vector `t ∈ ℤ^ι`. -/
def pairT {ι : Type*} [Fintype ι] (v : ι → UnitAddCircle) (t : ι → ℤ) : UnitAddCircle :=
  ∑ i, t i • v i

/-- `dist_{𝕋^ι}(x, v) = min_{a ∈ ℤ^ι} ‖x − v − a‖₂` for a real vector `x` and a class `v ∈ 𝕋^ι`
(Section 2.3, p. 10): the infimum of `‖x − y‖₂` over all real vectors `y` lifting `v`. The set is
nonempty and bounded below by `0`, so the infimum is a genuine minimum. -/
noncomputable def distT {ι : Type*} [Fintype ι] (x : ι → ℝ) (v : ι → UnitAddCircle) : ℝ :=
  sInf {r | ∃ y : ι → ℝ, (∀ i, ((y i : ℝ) : UnitAddCircle) = v i) ∧ r = l2 (x - y)}

/-- `dist_{𝕋^ι}` between two real vectors, read as classes modulo `ℤ^ι`. -/
noncomputable def distTR {ι : Type*} [Fintype ι] (x y : ι → ℝ) : ℝ :=
  distT x (fun i => ((y i : ℝ) : UnitAddCircle))

/-- `log₂ x` (Section 2: all logarithms are base two unless written `ln`). -/
noncomputable def log2 (x : ℝ) : ℝ := Real.logb 2 x

/-- `d = ⌈√n⌉ + ⌈c log₂ n⌉` (Sections 3.1, 4.1.1, 4.2). -/
noncomputable def dParam (n : ℕ) (c : ℝ) : ℕ :=
  ⌈Real.sqrt n⌉₊ + ⌈c * log2 n⌉₊

/-- The batch size `b = ⌈√n⌉` (Sections 3.1, 4.1.1). -/
noncomputable def bParam (n : ℕ) : ℕ := ⌈Real.sqrt n⌉₊

/-- The Gaussian width `R = e^{35m}` (Section 4.1.1, p. 13). -/
noncomputable def Rparam (m : ℕ) : ℝ := Real.exp (35 * m)

/-- `ℓ = ⌈log₂(2√m R)⌉`, the number of qubits per integer coordinate (Section 4.1.1, p. 13). -/
noncomputable def ellParam (m : ℕ) : ℕ :=
  ⌈log2 (2 * Real.sqrt m * Rparam m)⌉₊

/-- The grid modulus `D = 2^ℓ` (Section 4.1.1, p. 13). -/
noncomputable def Dparam (m : ℕ) : ℕ := 2 ^ ellParam m

/-- The number of lattice-recovery samples `q = m + ⌈c log₂ n⌉` (Section 4.1.1, p. 14). -/
noncomputable def qParam (n m : ℕ) (c : ℝ) : ℕ := m + ⌈c * log2 n⌉₊

/-- The centered representative `k − D/2 ∈ {−D/2, …, D/2 − 1}` of `k ∈ {0, …, D − 1}`
(Section 4.1.1, p. 14), for even `D`. -/
def ctr {D : ℕ} (k : Fin D) : ℤ := (k : ℤ) - (D / 2 : ℕ)

/-- An invariant-factor decomposition of a subgroup `H ≤ G` with cyclic generators
(Section 2.2, pp. 8–9): factors `2 ≤ f₁ ∣ f₂ ∣ ⋯ ∣ f_r`, generators `y_i ∈ H` of order `f_i`, and
`x ↦ Σ_i x_i y_i` is a bijection `∏_i ℤ/f_i → H`. Trivial factors are omitted, so `H = 0` is the
empty decomposition `r = 0`. -/
def IsInvFactorDecompOf {G : Type*} [AddCommGroup G] (H : AddSubgroup G) {r : ℕ}
    (f : Fin r → ℕ) (y : Fin r → G) : Prop :=
  (∀ i, 2 ≤ f i) ∧ (∀ i j, i ≤ j → f i ∣ f j) ∧ (∀ i, y i ∈ H) ∧ (∀ i, addOrderOf (y i) = f i) ∧
    Function.Injective (fun x : (i : Fin r) → Fin (f i) => ∑ i, ((x i : ℕ)) • y i) ∧
    ∀ h ∈ H, ∃ x : (i : Fin r) → Fin (f i), ∑ i, ((x i : ℕ)) • y i = h

/-- The rank `r(G)`: the minimum number of elements generating `G` (Section 2, p. 8). -/
noncomputable def minGens (G : Type*) [AddCommGroup G] : ℕ :=
  sInf {k | ∃ s : Fin k → G, AddSubgroup.closure (Set.range s) = ⊤}

end BBAbelianDecomp


