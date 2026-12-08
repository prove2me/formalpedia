-- Prove2me | Definitions.hex_4f.hex_1e.Def_ThermalShadow_Lindblad
-- name    : ThermalShadow_Lindblad
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:01:30.584185+00:00
-- url     : https://prove2.me/theorems/4f1e8af9-dc24-5168-8019-8c6bc9247c51
-- title:
--   Lindbladians, Definition 2 (detailed-balanced continuous-time measurement), the Dyson trajectory law of $E_t$, and $\bar E^t_\tau$
-- statement:
--   Let $L_1,\dots,L_\ell$ be Lindblad operators and $C$ a Hermitian coherent term.
--
--   * **Lindbladian.** $\mathcal L[X]=-i[C,X]+\sum_j\big(L_jXL_j^\dagger-\tfrac12\{L_j^\dagger L_j,X\}\big)$. The evolution is $e^{t\mathcal L}$.
--   * **Definition 2.** $(\{L_j\},C)$ is a $\rho$-detailed-balanced continuous-time measurement for $A$ with coefficients $\lambda_j\in[-1,1]$ and jump-rate bound $\Lambda$ if: $C$ is Hermitian; $\|\sum_jL_j^\dagger L_j\|\le\Lambda$ (the paper's $O(1)$); $\mathcal L$ is KMS-detailed-balanced w.r.t. $\rho$; and $\langle A\rangle_\rho=\sum_j\lambda_j\langle L_j^\dagger L_j\rangle_\rho$.
--   * **Trajectories.** Let $H_{\rm eff}=-iC-\tfrac12\sum_jL_j^\dagger L_j$. The trajectory with jumps $(j_1,t_1),\dots,(j_k,t_k)$, $0<t_1<\dots<t_k<t$, has operator $K=e^{(t-t_k)H_{\rm eff}}L_{j_k}e^{(t_k-t_{k-1})H_{\rm eff}}\cdots L_{j_1}e^{t_1H_{\rm eff}}$. By the Duhamel–Dyson series, the label sequence $(j_1,\dots,j_k)$ is recorded by $E_t$ with probability $\int_{0<t_1<\dots<t_k<t}\operatorname{Tr}[K\rho K^\dagger]\,dt$. Estimator (4) counts jumps.
--   * **Coarse-grained instrument $\bar E^t_\tau$.** Let $N=\lfloor t/\tau\rfloor$. The windows are $(w\tau,(w+1)\tau]$, $w<N$. A coarse record gives, for each window, the label of its single jump or none. The record's branch is $\sigma\mapsto\int K\sigma K^\dagger\,dt$ over jump times in the windows of its jumps. Records with two jumps in one window, or with a jump after $N\tau$, are dropped.
--
--   **Formalization Note** $\mathcal L$ is written as a superoperator matrix on $\iota\times\iota$ (the sandwich $X\mapsto PXQ$ has entries $P_{ac}Q_{db}$), and $e^{t\mathcal L}$ is its matrix exponential. Jump labels are $0,\dots,\ell-1$. Integrals use Lebesgue measure. The branch of a coarse record is computed as the integral over all $N$ window coordinates divided by $\tau^{N-k}$; the integrand does not depend on the non-jump coordinates, so this equals the integral over the jump times.
-- source:
--   Chen, Gilyén, Efficiently estimating quantum thermal properties from exponentially fewer samples, arXiv:2603.16845v2, Definition 2 and the displays after it, p. 12; estimator (4), p. 12

import Mathlib
import Definitions.hex_d7.hex_ea.Def_ThermalShadow_MeasChannel

/-!
# Lindbladians, detailed-balanced continuous-time measurements (Definition 2), the trajectory law of
`E_t` and the coarse-grained instrument `Ē^t_τ`

Chen, Gilyén, arXiv:2603.16845v2, Definition 2 and the displays after it (p. 12), estimator (4)
(p. 12).

**Lindbladian.** Lindblad operators `L_0, …, L_{ℓ−1}` (the paper's `j ∈ [ℓ]`, 0-indexed) and a
Hermitian coherent term `C` give
`𝓛[X] = −i[C, X] + ∑_j (L_j X L_j† − ½{L_j†L_j, X})`.
It is written as a superoperator matrix `lindbladSuper C L` on `ι × ι`, acting on matrices by
`superApply`. The sandwich `X ↦ P X Q` is the superoperator `((a,b),(c,d)) ↦ P_{ac} Q_{db}`.
`evolve t C L ρ = e^{t𝓛}[ρ]` uses the exponential of the superoperator matrix.

**Definition 2.** `IsCTMeasurement ρ A C L lam Λ`: `C` is Hermitian; `‖∑_j L_j†L_j‖ ≤ Λ` (the
uniform `O(1)` jump-rate bound, written as an explicit parameter `Λ`); `𝓛` is KMS-detailed-balanced
w.r.t. `ρ`; and `⟨A⟩_ρ = ∑_j λ_j ⟨L_j†L_j⟩_ρ` with `λ_j ∈ [−1, 1]`.

**Trajectories.**
* `H_eff = −iC − ½ ∑_j L_j†L_j`.
* The trajectory with jumps `(j_1, t_1), …, (j_k, t_k)`, `0 < t_1 < ⋯ < t_k < t`, has operator
  `K = e^{(t−t_k)H_eff} L_{j_k} e^{(t_k−t_{k−1})H_eff} ⋯ L_{j_1} e^{t_1 H_eff}` (`trajOp`).
* The Duhamel–Dyson series `e^{t𝓛}[ρ] = ∑_k ∑_{j} ∫_{t>t_k>⋯>t_1>0} K ρ K† dt` makes
  `Tr[K ρ K†] dt_1 ⋯ dt_k` the law of the recorded trajectory under `E_t`.
* `labelProb t C L ρ js` is the probability that the jump labels, in time order, are exactly `js`.
  It is the integral of `Tr[KρK†]` over the time simplex `{0 < t_1 < ⋯ < t_k < t}` with Lebesgue
  measure.
* Estimator (4) counts the jumps of each label.

**Coarse-grained instrument `Ē^t_τ`.**
* Let `N = ⌊t/τ⌋`. The windows are `(wτ, (w+1)τ]` for `w = 0, …, N−1`. A coarse record is
  `r : Fin N → Option (Fin ℓ)`, giving the label of the single jump in each window or none; jump
  time `t_i` is rounded up to `t̄_i = (w+1)τ`.
* The outcome-`r` branch is `Ē_r[σ] = ∫_{t_i ∈ (t̄_i − τ, t̄_i]} K σ K† dt`, integrated over the
  jump times in the windows of the jumps. Records with two jumps in one window, or with a jump in
  `(Nτ, t]`, are dropped.
* `coarseInstr` computes this integral over all `N` window coordinates, the non-jump coordinates
  included, and divides by `τ^{N−k}`. The integrand does not depend on the non-jump coordinates, so
  this is the same integral.
-/

namespace ThermalShadow

open Matrix
open scoped MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The superoperator matrix of `X ↦ P X Q`: entry `((a, b), (c, d))` is `P_{ac} Q_{db}`. -/
def sandwich (P Q : Matrix ι ι ℂ) : Matrix (ι × ι) (ι × ι) ℂ :=
  Matrix.of fun x y => P x.1 y.1 * Q y.2 x.2

/-- A superoperator matrix applied to a matrix: `(Φ X)_{ab} = ∑_{c,d} Φ_{(a,b),(c,d)} X_{cd}`. -/
def superApply (Φ : Matrix (ι × ι) (ι × ι) ℂ) (X : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun a b => ∑ c, ∑ d, Φ (a, b) (c, d) * X c d

/-- The Lindbladian `𝓛[X] = −i[C, X] + ∑_j (L_j X L_j† − ½{L_j†L_j, X})` as a superoperator
matrix (Definition 2, p. 12). -/
noncomputable def lindbladSuper {ℓ : ℕ} (C : Matrix ι ι ℂ) (L : Fin ℓ → Matrix ι ι ℂ) :
    Matrix (ι × ι) (ι × ι) ℂ :=
  (-Complex.I) • (sandwich C 1 - sandwich 1 C) +
    ∑ j, (sandwich (L j) (L j)ᴴ -
      (1 / 2 : ℂ) • (sandwich ((L j)ᴴ * L j) 1 + sandwich 1 ((L j)ᴴ * L j)))

/-- The Lindbladian `𝓛` as a map on matrices. -/
noncomputable def lindblad {ℓ : ℕ} (C : Matrix ι ι ℂ) (L : Fin ℓ → Matrix ι ι ℂ)
    (X : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  superApply (lindbladSuper C L) X

/-- The evolution `e^{t𝓛}[ρ]`. -/
noncomputable def evolve {ℓ : ℕ} (t : ℝ) (C : Matrix ι ι ℂ) (L : Fin ℓ → Matrix ι ι ℂ)
    (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  superApply (mexp ((t : ℂ) • lindbladSuper C L)) ρ

/-- **Definition 2** (p. 12), with the `O(1)` jump-rate bound as the explicit parameter `Λ`:
`({L_j}, C)` is a `ρ`-detailed-balanced continuous-time measurement for `A` with coefficients
`λ`. -/
def IsCTMeasurement {ℓ : ℕ} (ρ A C : Matrix ι ι ℂ) (L : Fin ℓ → Matrix ι ι ℂ) (lam : Fin ℓ → ℝ)
    (Λ : ℝ) : Prop :=
  C.IsHermitian ∧
  opNorm (∑ j, (L j)ᴴ * L j) ≤ Λ ∧
  IsKMSBalanced ρ (lindblad C L) ∧
  (∀ j, -1 ≤ lam j ∧ lam j ≤ 1) ∧
  expect ρ A = ∑ j, lam j * expect ρ ((L j)ᴴ * L j)

/-- The effective non-Hermitian generator `H_eff = −iC − ½ ∑_j L_j†L_j`. -/
noncomputable def effGen {ℓ : ℕ} (C : Matrix ι ι ℂ) (L : Fin ℓ → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (-Complex.I) • C - (1 / 2 : ℂ) • ∑ j, (L j)ᴴ * L j

/-- The trajectory operator
`K = e^{(t−t_k)H_eff} L_{j_k} e^{(t_k−t_{k−1})H_eff} ⋯ L_{j_1} e^{t_1 H_eff}` for the jumps
`steps = [(j_1, t_1), …, (j_k, t_k)]` in time order (`t_0 = 0`). -/
noncomputable def trajOp {ℓ : ℕ} (C : Matrix ι ι ℂ) (L : Fin ℓ → Matrix ι ι ℂ) (t : ℝ)
    (steps : List (Fin ℓ × ℝ)) : Matrix ι ι ℂ :=
  let acc := steps.foldl
    (fun (p : Matrix ι ι ℂ × ℝ) (js : Fin ℓ × ℝ) =>
      (L js.1 * mexp (((js.2 - p.2 : ℝ) : ℂ) • effGen C L) * p.1, js.2))
    ((1 : Matrix ι ι ℂ), (0 : ℝ))
  mexp (((t - acc.2 : ℝ) : ℂ) • effGen C L) * acc.1

/-- The time simplex `{ts : 0 < t_1 < ⋯ < t_k < t}` (0-indexed coordinates). -/
def timeSimplex (k : ℕ) (t : ℝ) : Set (Fin k → ℝ) :=
  {ts | (∀ i, 0 < ts i ∧ ts i < t) ∧ StrictMono ts}

/-- The probability under `E_t` applied to `ρ` that the recorded jump labels, in time order, are
`js`: `∫_{0<t_1<⋯<t_k<t} Tr[K ρ K†] dt_1 ⋯ dt_k` (Duhamel–Dyson series, p. 12). -/
noncomputable def labelProb {ℓ : ℕ} (t : ℝ) (C : Matrix ι ι ℂ) (L : Fin ℓ → Matrix ι ι ℂ)
    (ρ : Matrix ι ι ℂ) (js : List (Fin ℓ)) : ℝ :=
  ∫ ts in timeSimplex js.length t,
    (Matrix.trace (trajOp C L t (List.ofFn fun i => (js.get i, ts i)) * ρ *
      (trajOp C L t (List.ofFn fun i => (js.get i, ts i)))ᴴ)).re

/-- The jumps of a coarse record `r` with jump-time coordinates `ts`, in time order. -/
def coarseSteps {ℓ N : ℕ} (r : Fin N → Option (Fin ℓ)) (ts : Fin N → ℝ) : List (Fin ℓ × ℝ) :=
  (List.finRange N).filterMap fun w => (r w).map fun j => (j, ts w)

/-- The number of jumps of a coarse record. -/
def coarseJumps {ℓ N : ℕ} (r : Fin N → Option (Fin ℓ)) : ℕ :=
  ((List.finRange N).filter fun w => (r w).isSome).length

/-- The box of window coordinates: `ts w ∈ (wτ, (w+1)τ]` for every window `w < N`. -/
def windowBox (N : ℕ) (τ : ℝ) : Set (Fin N → ℝ) :=
  Set.pi Set.univ fun w => Set.Ioc ((w : ℝ) * τ) (((w : ℝ) + 1) * τ)

/-- The outcome-`r` branch of `Ē^t_τ` (p. 12), `N = ⌊t/τ⌋`:
`Ē_r[σ] = ∫_{t_i ∈ (t̄_i − τ, t̄_i]} K σ K† dt` over the jump times of `r`. It is computed entrywise
as the integral over all window coordinates divided by `τ^{N−k}`. -/
noncomputable def coarseInstr {ℓ : ℕ} (t τ : ℝ) (C : Matrix ι ι ℂ) (L : Fin ℓ → Matrix ι ι ℂ)
    (r : Fin ⌊t / τ⌋₊ → Option (Fin ℓ)) (σ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun a b =>
    ((τ ^ (⌊t / τ⌋₊ - coarseJumps r))⁻¹ : ℂ) *
      ∫ ts in windowBox ⌊t / τ⌋₊ τ,
        (trajOp C L t (coarseSteps r ts) * σ * (trajOp C L t (coarseSteps r ts))ᴴ) a b

end ThermalShadow


