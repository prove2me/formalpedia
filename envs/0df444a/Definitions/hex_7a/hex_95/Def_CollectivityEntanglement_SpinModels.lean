-- Prove2me | Definitions.hex_7a.hex_95.Def_CollectivityEntanglement_SpinModels
-- name    : CollectivityEntanglement_SpinModels
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:36:43.690844+00:00
-- url     : https://prove2.me/theorems/7a95901e-01d4-52de-8bc5-5e47e95d8ab5
-- title:
--   The dimer Hamiltonian and the Fourier-paired spin family $H_F$
-- statement:
--   Qubit operators $\sigma^\pm$, $n=\sigma^+\sigma^-$, $\sigma^x$; nearest-neighbour perfect matchings and $H_{\rm dimer}=\sum_i(1-\sigma^z_i)/2-n^{-\beta}\sum_{(i,j)\in M}\sigma^x_i\sigma^x_j$ (S.25); the half $A=\{x_1<\ell_\Lambda/2\}$, lexicographic enumerations, $F_{ab}=\ell_\Lambda^{\alpha-D}e^{2\pi iab/N_h}r_{ab}^{-\alpha}$ (S.731), $H_F=\sum_xn_x+\sum_{a,b}(F_{ab}\sigma^+_{x_A(a)}\sigma^+_{x_B(b)}+\overline{F_{ab}}\sigma^-_{x_B(b)}\sigma^-_{x_A(a)})$, $\Delta_F=E_1-E_0$, $f=\|F\|$, $W=\mathrm{Tr}FF^\dagger$, $R$ (S.737).
--
--   **Formalization Note** Eq. (S.730) pairs the creation term with its Hermitian conjugate: the annihilation term carries $\overline{F_{ab}}$ (the overline is printed in the PDF, p. 77, PDF 92), and $H_F$ is defined exactly so.
-- source:
--   D. Kim, T. Kuwahara, Collectivity limits quantum entanglement, arXiv:2609.36113v2, Proposition 1, Eq. (S.25), p. 5 (PDF 20); Supplementary Note 12 A-B, Eqs. (S.729)-(S.737), pp. 77-78 (PDF 92-93)

import Mathlib
import Definitions.hex_89.hex_f5.Def_CollectivityEntanglement_Induction

set_option autoImplicit false

open scoped BigOperators Matrix

noncomputable section

namespace CollectivityEntanglement

/-!
# The dimer Hamiltonian and the Kac-normalized Fourier-paired spin family `H_F`

D. Kim and T. Kuwahara, arXiv:2609.36113v2, Proposition 1, Eq. (S.25), p. 5 (PDF 20);
Supplementary Note 12 A-B, Eqs. (S.729)-(S.731), (S.737), pp. 77-78 (PDF 92-93).

**Formalization Note.** Qubits carry the basis `|0⟩, |1⟩` (`Fin 2`), with `σ⁺ = |1⟩⟨0|`,
`σ⁻ = |0⟩⟨1|`, `n = σ⁺σ⁻ = |1⟩⟨1| = (1 − σ^z)/2` and `σ^x = σ⁺ + σ⁻`. A nearest-neighbour perfect
matching `M` of the box is an involution `m` without fixed points with `r_{x,m(x)} = 1`; the dimers
are the pairs `{x, m(x)}`. For `H_F` the box is open, `ℓ` is even, `A = {x : x₁ < ℓ/2}` (the first
coordinate is index `0 : Fin D`), `B = Λ ∖ A`, and the lexicographic enumerations (first coordinate
most significant) are `x_A(a)` with `a = rank(x)` and `x_B(b)` with `b = rank(x) − N_h`,
`rank(x) = Σ_k x_k ℓ^{D−1−k}`, `N_h = n/2` (the sites of `A` are exactly those of rank `< N_h`).

Eq. (S.730) pairs the creation term `F_{ab} σ⁺_{x_A(a)} σ⁺_{x_B(b)}` with its Hermitian conjugate
`conj(F_{ab}) σ⁻_{x_B(b)} σ⁻_{x_A(a)}` (the overline on `F_{ab}` is printed in the PDF, p. 77); `H_F`
below is exactly this Hermitian operator.
-/

open Classical

/-- `σ⁺ = |1⟩⟨0|`. -/
def sigPlus : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 0 1

/-- `σ⁻ = |0⟩⟨1|`. -/
def sigMinus : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1

/-- `n = σ⁺σ⁻ = |1⟩⟨1| = (1 − σ^z)/2`. -/
def numOp : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 1 1

/-- `σ^x = σ⁺ + σ⁻`. -/
def sigX : Matrix (Fin 2) (Fin 2) ℂ := sigPlus + sigMinus

/-- A nearest-neighbour perfect matching of the box, as a fixed-point-free involution `m` with
`r_{x,m(x)} = 1`. -/
def IsNNPerfectMatching (bc : BC) {D ℓ : ℕ} (m : Site D ℓ → Site D ℓ) : Prop :=
  ∀ x, m x ≠ x ∧ m (m x) = x ∧ dist bc x (m x) = 1

/-- The dimer Hamiltonian (S.25), `H_dimer = Σ_i (1 − σ^z_i)/2 − ε_n Σ_{(i,j)∈M} σ^x_iσ^x_j`,
`ε_n = n^{−β}`, with its two-local decomposition. -/
def hDimer {D ℓ : ℕ} (α : ℝ) (m : Site D ℓ → Site D ℓ) : TwoLocal (microDims D ℓ 2) where
  h1 x := siteOp x numOp
  h2 x y := if y = m x ∧ y ≠ x then
      (-(((nSites D ℓ : ℝ) ^ (-beta D α) : ℝ) : ℂ)) • (siteOp x sigX * siteOp y sigX)
    else 0

/-- The lexicographic rank `Σ_k x_k ℓ^{D−1−k}` of a site (first coordinate most significant). -/
def lexRank {D ℓ : ℕ} (x : Site D ℓ) : ℕ := ∑ k : Fin D, (x k : ℕ) * ℓ ^ (D - 1 - (k : ℕ))

/-- The half `A = {x : x₁ < ℓ/2}` (Eq. (S.729)). -/
def halfA (D ℓ : ℕ) : Finset (Site D ℓ) :=
  Finset.univ.filter fun x => ∀ k : Fin D, (k : ℕ) = 0 → 2 * (x k : ℕ) < ℓ

/-- `N_h = n/2`. -/
def Nh (D ℓ : ℕ) : ℕ := nSites D ℓ / 2

/-- The coupling `F_{ab} = ℓ^{α−D} e^{2πi ab/N_h} r_{ab}^{−α}` (Eq. (S.731)) between the sites
`x = x_A(a) ∈ A` and `y = x_B(b) ∈ B`, `r_{ab} = ‖x − y‖₁`. -/
def Fsite {D ℓ : ℕ} (α : ℝ) (x y : Site D ℓ) : ℂ :=
  (((ℓ : ℝ) ^ (α - D) * ((dist BC.open_ x y : ℝ) ^ (-α)) : ℝ) : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * (lexRank x : ℂ) * ((lexRank y - Nh D ℓ : ℕ) : ℂ) /
      (Nh D ℓ : ℂ))

/-- The coupling matrix `F = (F_{ab})_{a,b < N_h}` (Eq. (S.731)). -/
def Fmat (D ℓ : ℕ) (α : ℝ) : Matrix (Fin (Nh D ℓ)) (Fin (Nh D ℓ)) ℂ :=
  fun a b => ∑ x ∈ halfA D ℓ, ∑ y ∈ (halfA D ℓ)ᶜ,
    if lexRank x = a ∧ lexRank y = Nh D ℓ + b then Fsite α x y else 0

/-- The pair term `F_{ab} σ⁺_{x}σ⁺_{y} + conj(F_{ab}) σ⁻_{y}σ⁻_{x}` for `x = x_A(a)`, `y = x_B(b)`
(Eq. (S.730)). -/
def pairF {D ℓ : ℕ} (α : ℝ) (x y : Site D ℓ) : Op (microDims D ℓ 2) :=
  Fsite α x y • (siteOp x sigPlus * siteOp y sigPlus) +
    star (Fsite α x y) • (siteOp y sigMinus * siteOp x sigMinus)

/-- The two-local decomposition of `H_F` (Eq. (S.730)): `h_x = n_x`, and the pair
term of `x ∈ A`, `y ∈ B` is `pairF x y` (symmetrized), all other pair terms vanish. -/
def hF (D ℓ : ℕ) (α : ℝ) : TwoLocal (microDims D ℓ 2) where
  h1 x := siteOp x numOp
  h2 x y := if x ∈ halfA D ℓ ∧ y ∉ halfA D ℓ then pairF α x y
    else if y ∈ halfA D ℓ ∧ x ∉ halfA D ℓ then pairF α y x else 0

/-- `H_F` (Eq. (S.730)). -/
def HF (D ℓ : ℕ) (α : ℝ) : Op (microDims D ℓ 2) := (hF D ℓ α).ham

/-- `∆_F := E₁(H_F) − E₀(H_F)`, the two lowest eigenvalues counted with multiplicity (p. 77). -/
def gapF (D ℓ : ℕ) (α : ℝ) : ℝ := E1 (HF D ℓ α) - E0 (HF D ℓ α)

/-- `f := ‖F‖` (Eq. (S.737)). -/
def fF (D ℓ : ℕ) (α : ℝ) : ℝ := opNorm (Fmat D ℓ α)

/-- `W := Tr(FF†)` (Eq. (S.737)). -/
def WF (D ℓ : ℕ) (α : ℝ) : ℝ := (Fmat D ℓ α * (Fmat D ℓ α)ᴴ).trace.re

/-- `R := Σ_a (Σ_b |F_{ab}|²)² + Σ_b (Σ_a |F_{ab}|²)²` (Eq. (S.737)). -/
def RF (D ℓ : ℕ) (α : ℝ) : ℝ :=
  ∑ a, (∑ b, ‖Fmat D ℓ α a b‖ ^ 2) ^ 2 + ∑ b, (∑ a, ‖Fmat D ℓ α a b‖ ^ 2) ^ 2

end CollectivityEntanglement


