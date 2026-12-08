-- Prove2me | Definitions.hex_07.hex_00.Def_CollectivityEntanglement_Hamiltonian
-- name    : CollectivityEntanglement_Hamiltonian
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:13:20.002649+00:00
-- url     : https://prove2.me/theorems/07003b81-617c-58eb-a3c6-1e07c717b0d8
-- title:
--   Two-local Hamiltonians, the microscopic assumptions, and the constants of Theorem 1
-- statement:
--   A two-local Hamiltonian with its decomposition $H=\sum_ih_i+\sum_{i<j}h_{i,j}$ (S.6) (Hermitian terms, supports $\{i\}$, $\{i,j\}$, $h_{j,i}=h_{i,j}$); $H_{X,Y}$, $H_X$ (S.48), (S.50); local energy bounds (S.257); the Kac bound $\|h_{i,j}\|\le J\mu_{i,j}n^{-\beta}r_{i,j}^{-\alpha}$ (S.7); the local energy bound $g_0+J\gamma_0\le\bar g$ (S.10)-(S.12); the microscopic assumptions (S.6)-(S.13) bundled as `MicroAssump`; $\Xi_{D,\alpha,\mu_0}$ (S.219), $C_{\rm mic}$ (S.223), $C_{\rm arb}$ (S.224) and the three-branch scales $f_\alpha(n)$, $g_\alpha(n)$ of (S.221)-(S.222).
--
--   **Formalization Note** $\bar g$ is a fixed upper bound on $g_0+J\gamma_0$ and $\Delta$ a fixed lower bound on the gap, as in Supplementary Note 1 A; the sum over $i<j$ is half the sum over ordered pairs.
-- source:
--   D. Kim, T. Kuwahara, Collectivity limits quantum entanglement, arXiv:2609.36113v2, Supplementary Note 1 A, Eqs. (S.6)-(S.14), p. 3 (PDF 18); Eqs. (S.219)-(S.224), p. 25 (PDF 40)

import Mathlib
import Definitions.hex_01.hex_f6.Def_CollectivityEntanglement_Lattice

set_option autoImplicit false

open scoped BigOperators Matrix

noncomputable section

namespace CollectivityEntanglement

/-!
# Two-local Hamiltonians, the microscopic assumptions and the constants of Theorem 1

D. Kim and T. Kuwahara, arXiv:2609.36113v2, Supplementary Note 1 A, Eqs. (S.6)-(S.14),
pp. 3 (PDF 18); Note 2 A, Eqs. (S.48)-(S.50), pp. 7 (PDF 22); Note 4 B, Eq. (S.240), p. 28
(PDF 43); Note 3, Eqs. (S.219)-(S.224), p. 25 (PDF 40).

**Formalization Note.** A two-local Hamiltonian is given with its decomposition (the centering of
Note 2 depends on it): one-site terms `h_i` supported on `{i}` and pair terms `h_{i,j} = h_{j,i}`
supported on `{i, j}`, all Hermitian, with `h_{i,i} = 0`. The sum over pairs `i < j` is written as
half the sum over ordered pairs `i ≠ j`, which is the same operator by the symmetry
`h_{j,i} = h_{i,j}`. The microscopic assumptions (S.6)-(S.13) on the box are bundled in
`MicroAssump`. Following Supplementary Note 1 A ("D, α, d, J, µ₀, ḡ, and the gap lower bound ∆ are
fixed independently of n"), `ḡ` is a fixed upper bound on `g₀ + Jγ₀` and `∆` a fixed lower bound on
the gap: `MicroAssump` asks `‖h_i‖ + J n^{−β} Σ_{j≠i'} µ_{i',j} r_{i',j}^{−α} ≤ ḡ` for all sites
`i, i'` (equivalently `g₀ + Jγ₀ ≤ ḡ`) and `H − E₀ ≥ ∆(1 − |Ω⟩⟨Ω|)` with a unit ground vector `Ω`.
-/

open Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A two-local Hamiltonian given by its terms: `h1 i = h_i` and `h2 i j = h_{i,j}`. -/
structure TwoLocal (dims : ι → ℕ) where
  /-- one-site terms `h_i` -/
  h1 : ι → Op dims
  /-- pair terms `h_{i,j}` -/
  h2 : ι → ι → Op dims

namespace TwoLocal

variable {dims : ι → ℕ}

/-- The decomposition is admissible (Eq. (S.6)): Hermitian terms, `h_i` supported on `{i}`,
`h_{i,j} = h_{j,i}` supported on `{i, j}`, and `h_{i,i} = 0`. -/
def IsValid (h : TwoLocal dims) : Prop :=
  (∀ i, (h.h1 i).IsHermitian ∧ IsSupportedOn (h.h1 i) {i}) ∧
  (∀ i j, h.h2 i j = h.h2 j i) ∧
  (∀ i j, i ≠ j → (h.h2 i j).IsHermitian ∧ IsSupportedOn (h.h2 i j) {i, j}) ∧
  (∀ i, h.h2 i i = 0)

/-- `H = Σ_i h_i + Σ_{i<j} h_{i,j}` (Eq. (S.6)). -/
def ham (h : TwoLocal dims) : Op dims :=
  ∑ i, h.h1 i + (1 / 2 : ℂ) • ∑ i, ∑ j ∈ (Finset.univ.filter fun j => j ≠ i), h.h2 i j

/-- `H_{X,Y} := Σ_{i∈X, j∈Y} h_{i,j}` for disjoint `X, Y` (Eq. (S.48)). -/
def inter (h : TwoLocal dims) (X Y : Finset ι) : Op dims := ∑ i ∈ X, ∑ j ∈ Y, h.h2 i j

/-- The internal Hamiltonian `H_X := Σ_{i∈X} h_i + Σ_{i<j ∈ X} h_{i,j}` (Eq. (S.50)). -/
def internal (h : TwoLocal dims) (X : Finset ι) : Op dims :=
  ∑ i ∈ X, h.h1 i + (1 / 2 : ℂ) • ∑ i ∈ X, ∑ j ∈ X.erase i, h.h2 i j

/-- The local energy bound `max_i (‖h_i‖ + Σ_{j≠i} J_{ij}) ≤ g` for bounding weights `Jb`
with `‖h_{i,j}‖ ≤ Jb i j` (Eq. (S.257)); with `Jb i j = ‖h_{i,j}‖` this is the hypothesis of
Lemma 8. -/
def LocalBound (h : TwoLocal dims) (Jb : ι → ι → ℝ) (g : ℝ) : Prop :=
  (∀ i j, i ≠ j → opNorm (h.h2 i j) ≤ Jb i j) ∧ (∀ i j, Jb i j = Jb j i) ∧
  ∀ i, opNorm (h.h1 i) + ∑ j ∈ (Finset.univ.filter fun j => j ≠ i), Jb i j ≤ g

end TwoLocal

/-- Microscopic sites carry `ℂ^d`. -/
abbrev microDims (D ℓ d : ℕ) : Site D ℓ → ℕ := fun _ => d

/-- The Kac bound (S.7)-(S.8): `‖h_{i,j}‖ ≤ J µ_{i,j} n^{−β} r_{i,j}^{−α}` for `i ≠ j`. -/
def KacPairBound (bc : BC) {D ℓ d : ℕ} (α J μ0 : ℝ) (h : TwoLocal (microDims D ℓ d)) : Prop :=
  ∀ i j, i ≠ j → opNorm (h.h2 i j) ≤
    J * muW bc μ0 i j * ((nSites D ℓ : ℝ) ^ (-beta D α)) * ((dist bc i j : ℝ) ^ (-α))

/-- The local energy bound with a fixed `ḡ ≥ g₀ + Jγ₀` (Eqs. (S.10), (S.12)):
`‖h_i‖ + J n^{−β} Σ_{j≠i'} µ_{i',j} r_{i',j}^{−α} ≤ ḡ` for all sites `i, i'`. -/
def LocalEnergyBound (bc : BC) {D ℓ d : ℕ} (α J μ0 gbar : ℝ) (h : TwoLocal (microDims D ℓ d)) :
    Prop :=
  ∀ i i' : Site D ℓ, opNorm (h.h1 i) + J * kacRowSum bc α μ0 i' ≤ gbar

/-- The microscopic assumptions of Supplementary Note 1 A for a Hamiltonian `H = ham h` on the box
`{0,…,ℓ−1}^D` with boundary condition `bc` and local dimension `d`: a valid two-local
decomposition (S.6), the Kac bound (S.7)-(S.8), the local energy bound `g₀ + Jγ₀ ≤ ḡ` (S.10)-(S.12),
and a unique normalized ground state `Ω` with ground energy `E₀` and gap at least `∆` (S.13). The
fixed parameters (`D ≥ 1`, `0 ≤ α < D`, `d ≥ 2`, `µ₀ ≥ 1`, `∆ > 0`, `n ≥ 2`) are hypotheses of each
statement. -/
def MicroAssump (bc : BC) {D ℓ d : ℕ} (α J μ0 gbar Δ : ℝ) (h : TwoLocal (microDims D ℓ d))
    (Ω : Vec (microDims D ℓ d)) (E : ℝ) : Prop :=
  h.IsValid ∧ KacPairBound bc α J μ0 h ∧ LocalEnergyBound bc α J μ0 gbar h ∧
  IsGappedGroundState h.ham Ω E Δ

/-- The geometric constant `Ξ_{D,α,µ₀}` (Eq. (S.219)). -/
def Xi (D : ℕ) (α μ0 : ℝ) : ℝ :=
  if α < D / 2 then aD D * (D : ℝ) ^ ((D : ℝ) - 2 * α) * (1 + 1 / ((D : ℝ) - 2 * α)) +
      ((3 : ℝ) ^ D - 1) * (μ0 ^ 2 - 1)
  else if α = D / 2 then aD D * (1 + Real.log D) + ((3 : ℝ) ^ D - 1) * (μ0 ^ 2 - 1)
  else aD D * (1 + 1 / (2 * α - D)) + ((3 : ℝ) ^ D - 1) * (μ0 ^ 2 - 1)

/-- `C_mic := 16 d⁴ (J/∆)² (ḡ/∆) Ξ_{D,α,µ₀}` (Eq. (S.223)). -/
def Cmic (D d : ℕ) (α J μ0 gbar Δ : ℝ) : ℝ :=
  16 * (d : ℝ) ^ 4 * (J / Δ) ^ 2 * (gbar / Δ) * Xi D α μ0

/-- `C_arb := [1 + log(d − 1)] max{1, C_mic}` (Eq. (S.224)), natural logarithm. -/
def Carb (D d : ℕ) (α J μ0 gbar Δ : ℝ) : ℝ :=
  (1 + Real.log ((d : ℝ) - 1)) * max 1 (Cmic D d α J μ0 gbar Δ)

/-- The occupation scale `f_α(n)` of Eq. (S.221): `n^{−1}`, `log(en)/n`, `n^{−2β}` for
`α < D/2`, `α = D/2`, `D/2 < α`. -/
def fAlpha (D : ℕ) (α : ℝ) (n : ℕ) : ℝ :=
  if α < D / 2 then (n : ℝ)⁻¹
  else if α = D / 2 then Real.log (Real.exp 1 * n) / n
  else (n : ℝ) ^ (-(2 * beta D α))

/-- The entropy scale `g_α(n)` of Eq. (S.222): `log(en)`, `(log(en))²`, `n^{2α/D−1} log(en)`. -/
def gAlpha (D : ℕ) (α : ℝ) (n : ℕ) : ℝ :=
  if α < D / 2 then Real.log (Real.exp 1 * n)
  else if α = D / 2 then Real.log (Real.exp 1 * n) ^ 2
  else (n : ℝ) ^ (2 * α / D - 1) * Real.log (Real.exp 1 * n)

end CollectivityEntanglement


