-- Prove2me | Definitions.hex_fe.hex_e9.Def_TrotterError_PowerLaw
-- name    : TrotterError_PowerLaw
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:02:46.990873+00:00
-- url     : https://prove2.me/theorems/fee9925e-18d7-5e77-a01e-4e9d603a19aa
-- title:
--   Power-law Hamiltonians on Λ ⊆ ℤ^d, the shells ΔB_γℓ, the truncated Hamiltonian H_trunc, H_lc and the even-odd ordering (85)
-- statement:
--   A power-law Hamiltonian with exponent $\alpha$ on a finite $\Lambda\subseteq\mathbb Z^d$ is $H=\sum_{i,j\in\Lambda}H_{ij}$ with $H_{ij}$ acting only on qubits $i,j$, $\|H_{ii}\|\le1$, $\|H_{ij}\|\le\|i-j\|_2^{-\alpha}$ ($i\ne j$) and $H_{ij}^\dagger=H_{ji}$. For $S\subseteq\Lambda$, $B_y=\{i:\min_{j\in S}\|i-j\|_2\le y\}$ (empty for $y<0$ or $S=\emptyset$) and $\Delta B_{\gamma\ell}=B_{\gamma\ell}\setminus B_{(\gamma-1)\ell}$. With $S(B)=\Lambda\cap\{\|i\|_2\le y_0\}$, the pair $(i,j)$ belongs to $H_1$ if $i,j\in B_\ell$; to $H_g$ ($2\le g\le\Gamma-1$) if both sites lie in $\Delta B_{g\ell}$ or one lies in $\Delta B_{(g-1)\ell}$ and the other in $\Delta B_{g\ell}$; to $H_\Gamma$ if $i,j\notin B_{(\Gamma-2)\ell}$ and not both lie in $\Delta B_{(\Gamma-1)\ell}$. $H_{\rm trunc}=\sum_\gamma H_\gamma$. $H_{\rm lc}$ is the sum of the terms with both sites within distance $R$ of $S(A)$. `IsEvenOddOrdered` is (85): $\pi_\upsilon=(2,4,6,\dots,1,3,5,\dots)$ for odd $\upsilon$ and $(1,3,5,\dots,2,4,6,\dots)$ for even $\upsilon$; `EvenOddCommuting` says even-indexed summands commute pairwise and so do odd-indexed ones.
--
--   **Formalization Note** (256)-(257) are read as a partition of the pairs: the cross-shell sum takes both orientations, and $H_\Gamma$ omits the pairs inside $\Delta B_{(\Gamma-1)\ell}$ that $H_{\Gamma-1}$ (or $H_1$ when $\Gamma=2$) already contains. This is what (259) asserts ($H-H_{\rm trunc}$ is exactly the pairs whose shells differ by at least 2); read literally the sums double count and miss pairs (see Lemma H.1). $H_{\rm lc}$ is defined in words only (p. 30); this is the reading fixed in the mission plan.
-- source:
--   Childs, Su, Tran, Wiebe, Zhu, A Theory of Trotter Error, arXiv:1912.08854v3, (227)-(228) pp. 59-60, (79)-(85) pp. 28-29, (255)-(257) and (264) pp. 64-65, p. 30

import Definitions.hex_18.hex_4e.Def_TrotterError_Qubits
import Definitions.hex_17.hex_78.Def_TrotterError_ProductFormula

open scoped Matrix.Norms.L2Operator

namespace TrotterError

noncomputable section

/-! # Power-law Hamiltonians on a lattice, shells, the truncated and light-cone Hamiltonians
(arXiv:1912.08854v3, (66) p. 25, (79)-(85) pp. 28-29, (227)-(228) pp. 59-60, (255)-(257) and (264)
pp. 64-65)

The lattice is a finite set `Λ ⊆ ℤ^d` of sites (one qubit per site); `‖·‖₂` is the Euclidean
distance. -/

/-- The Euclidean norm `‖j‖₂` of a lattice vector `j ∈ ℤ^d`. -/
def l2 {d : ℕ} (j : Fin d → ℤ) : ℝ := Real.sqrt (∑ i, ((j i : ℤ) : ℝ) ^ 2)

/-- A power-law Hamiltonian with exponent `α` on the finite lattice `Λ ⊆ ℤ^d` ((227)-(228), p. 60):
`H = Σ_{i,j ∈ Λ} H_{ij}` with `H_{ij}` acting nontrivially only on the qubits `i, j`,
`‖H_{ii}‖ ≤ 1` and `‖H_{ij}‖ ≤ ‖i − j‖₂^{−α}` for `i ≠ j`. `H` is a Hamiltonian (Hermitian); the
terms are paired so that `H_{ij}† = H_{ji}`. -/
structure PowerLawHam {d : ℕ} (Λ : Finset (Fin d → ℤ)) (α : ℝ) where
  /-- the terms `H_{ij}` -/
  term : Λ → Λ → QOp Λ
  supp : ∀ i j, SupportedOn ({i, j} : Set Λ) (term i j)
  adj : ∀ i j, (term i j).conjTranspose = term j i
  norm_diag : ∀ i, ‖term i i‖ ≤ 1
  norm_off : ∀ i j, i ≠ j → ‖term i j‖ ≤ l2 ((i : Fin d → ℤ) - (j : Fin d → ℤ)) ^ (-α)

namespace PowerLawHam

variable {d : ℕ} {Λ : Finset (Fin d → ℤ)} {α : ℝ}

/-- The Hamiltonian `H = Σ_{i,j ∈ Λ} H_{ij}` (227). -/
def H (Hm : PowerLawHam Λ α) : QOp Λ := ∑ i, ∑ j, Hm.term i j

open Classical in
/-- The part of `H` made of the terms `H_{ij}` whose pair `(i, j)` satisfies `P`. -/
def restrictTo (Hm : PowerLawHam Λ α) (P : Λ → Λ → Prop) : QOp Λ :=
  ∑ i, ∑ j, if P i j then Hm.term i j else 0

end PowerLawHam

open Classical in
/-- `B_y = {i ∈ Λ : dist(i, S) ≤ y}` (p. 28, p. 64), where `dist(i, S) = min_{j ∈ S} ‖i − j‖₂`.
For empty `S` it is empty (the distance to `∅` is `+∞`); for `y < 0` it is empty, which gives the
convention `B_{−ℓ} = ∅` of p. 28. -/
def ballAround {d : ℕ} {Λ : Finset (Fin d → ℤ)} (S : Finset Λ) (y : ℝ) : Finset Λ :=
  Finset.univ.filter (fun i => ∃ j ∈ S, l2 ((i : Fin d → ℤ) - (j : Fin d → ℤ)) ≤ y)

open Classical in
/-- The support `S(B)` of the observable in Appendix H: the sites of `Λ` in the closed
`d`-dimensional ball of radius `y₀` centred on the origin (p. 28, p. 64). -/
def centralBall {d : ℕ} (Λ : Finset (Fin d → ℤ)) (y₀ : ℝ) : Finset Λ :=
  Finset.univ.filter (fun i => l2 (i : Fin d → ℤ) ≤ y₀)

/-- The shell `ΔB_{γℓ} = B_{γℓ} ∖ B_{(γ−1)ℓ}` around `S` (p. 28); `ΔB_0 = B_0`. -/
def shell {d : ℕ} {Λ : Finset (Fin d → ℤ)} (S : Finset Λ) (ℓ γ : ℕ) : Finset Λ :=
  ballAround S ((γ : ℝ) * ℓ) \ ballAround S (((γ : ℝ) - 1) * ℓ)

/-- The pair `(i, j)` belongs to the summand `H_g` (`g = 1, …, Γ`) of the shell decomposition
(255)-(257), p. 64, around `S` with shell width `ℓ`:
* `g = 1`: `i, j ∈ B_ℓ` (255);
* `2 ≤ g ≤ Γ − 1`: both in `ΔB_{gℓ}`, or one in `ΔB_{(g−1)ℓ}` and the other in `ΔB_{gℓ}` (256);
* `g = Γ`: `i, j ∉ B_{(Γ−2)ℓ}` (257), except the pairs with both sites in `ΔB_{(Γ−1)ℓ}`, which
  already belong to `H_{Γ−1}` (to `H_1` when `Γ = 2`).
Each pair of sites thus belongs to at most one summand, and exactly the pairs listed in (259)
(sites in `ΔB_{γℓ}` and `ΔB_{νℓ}` with `ν ≥ γ + 2`, `γ ≤ Γ − 2`) belong to none. -/
def InPart {d : ℕ} {Λ : Finset (Fin d → ℤ)} (S : Finset Λ) (ℓ Γ g : ℕ) (i j : Λ) : Prop :=
  if g = 1 then i ∈ ballAround S (ℓ : ℝ) ∧ j ∈ ballAround S (ℓ : ℝ)
  else if g < Γ then
    (i ∈ shell S ℓ g ∧ j ∈ shell S ℓ g) ∨ (i ∈ shell S ℓ (g - 1) ∧ j ∈ shell S ℓ g) ∨
      (i ∈ shell S ℓ g ∧ j ∈ shell S ℓ (g - 1))
  else
    i ∉ ballAround S (((Γ : ℝ) - 2) * ℓ) ∧ j ∉ ballAround S (((Γ : ℝ) - 2) * ℓ) ∧
      ¬ (i ∈ shell S ℓ (Γ - 1) ∧ j ∈ shell S ℓ (Γ - 1))

namespace PowerLawHam

variable {d : ℕ} {Λ : Finset (Fin d → ℤ)} {α : ℝ}

/-- The summands `H_1, …, H_Γ` of the truncated Hamiltonian ((255)-(257), p. 64) for an observable
supported on the ball of radius `y₀` about the origin; `γ : Fin Γ` is the paper's `H_{γ+1}`. -/
def truncPart (Hm : PowerLawHam Λ α) (y₀ : ℝ) (ℓ Γ : ℕ) (γ : Fin Γ) : QOp Λ :=
  Hm.restrictTo (InPart (centralBall Λ y₀) ℓ Γ (γ.val + 1))

/-- The truncated Hamiltonian `H_trunc = Σ_{γ=1}^{Γ} H_γ` (p. 64). -/
def Htrunc (Hm : PowerLawHam Λ α) (y₀ : ℝ) (ℓ Γ : ℕ) : QOp Λ :=
  ∑ γ : Fin Γ, Hm.truncPart y₀ ℓ Γ γ

/-- The light-cone Hamiltonian `H_lc` of Proposition 13 (p. 30): the terms `H_{ij}` of `H` whose
sites both lie within distance `R` of the support `S(A)`, here `R = rΓℓ`. -/
def Hlc (Hm : PowerLawHam Λ α) (SA : Finset Λ) (R : ℝ) : QOp Λ :=
  Hm.restrictTo (fun i j => i ∈ ballAround SA R ∧ j ∈ ballAround SA R)

end PowerLawHam

/-- The stage ordering `(2, 4, 6, …, 1, 3, 5, …)` of (85)/(264) for odd stages, `0`-based:
position `γ` holds summand `evensFirst Γ γ`. -/
def evensFirst (Γ : ℕ) (γ : Fin Γ) : ℕ :=
  if γ.val < Γ / 2 then 2 * γ.val + 1 else 2 * (γ.val - Γ / 2)

/-- The stage ordering `(1, 3, 5, …, 2, 4, 6, …)` of (85)/(264) for even stages, `0`-based. -/
def oddsFirst (Γ : ℕ) (γ : Fin Γ) : ℕ :=
  if γ.val < (Γ + 1) / 2 then 2 * γ.val else 2 * (γ.val - (Γ + 1) / 2) + 1

/-- The permutations of a product formula obey the constraint (85)/(264), p. 29: `π_υ` lists the
even-indexed summands first for odd `υ` and the odd-indexed ones first for even `υ`
(stage `υ : Fin Υ` is the paper's `υ + 1`). -/
def IsEvenOddOrdered {Υ Γ : ℕ} (F : ProductFormula Υ Γ) : Prop :=
  ∀ υ γ, ((F.π υ γ : Fin Γ) : ℕ) = if υ.val % 2 = 0 then evensFirst Γ γ else oddsFirst Γ γ

/-- The summands with even indices commute pairwise, and so do those with odd indices
(the structure of the shell decomposition, p. 28). -/
def EvenOddCommuting {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : ℕ} (H : Fin Γ → Op ι) : Prop :=
  ∀ γ γ' : Fin Γ, γ.val % 2 = γ'.val % 2 → Commute (H γ) (H γ')

end

end TrotterError


