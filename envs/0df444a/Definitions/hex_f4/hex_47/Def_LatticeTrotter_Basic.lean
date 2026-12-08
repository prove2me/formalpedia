-- Prove2me | Definitions.hex_f4.hex_47.Def_LatticeTrotter_Basic
-- name    : LatticeTrotter_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:01:41.937564+00:00
-- url     : https://prove2.me/theorems/f4472d3d-e2c9-5bc3-b2fa-95a66dcfa798
-- title:
--   Operators, spectral norm, $e^{-itX}$, $\mathrm{Ad}$, $\mathrm{ad}$, the adjoint representation (42) and mixed partial derivatives
-- statement:
--   Operators on a finite-dimensional Hilbert space are complex matrices `Matrix ι ι ℂ` over a finite index type $\iota$. Every norm $\|\cdot\|$ is the **spectral norm** (the $\ell^2$ operator norm, Mathlib's scoped `Matrix.Norms.L2Operator` instances), never the entrywise norm.
--
--   - `U X t` $=e^{-itX}$ (matrix exponential), for real $t$.
--   - `Ad G Y` $=\mathrm{Ad}_G(Y)=GYG^{-1}$ (Eq. (38)); `ad X Y` $=\mathrm{ad}_X(Y)=[X,Y]=XY-YX$ (Eq. (39)); `AdExp X τ Y` $=\mathrm{Ad}_{e^{\tau X}}(Y)=e^{\tau X}Ye^{-\tau X}$.
--   - `compList [f₁,…,f_m]` $=f_1\circ\cdots\circ f_m$ (head outermost).
--   - `adjRep γ δ X Y Z τ` is the operator (42), $\mathrm{Ad}_{e^{\tau_1X_{11}}}\cdots\mathrm{Ad}_{e^{\tau_1X_{1\gamma_1}}}\mathrm{ad}_{Y_{11}}\cdots\mathrm{ad}_{Y_{1\delta_1}}\cdots\mathrm{Ad}_{e^{\tau_mX_{m1}}}\cdots\mathrm{Ad}_{e^{\tau_mX_{m\gamma_m}}}\mathrm{ad}_{Y_{m1}}\cdots\mathrm{ad}_{Y_{m\delta_m}}(Z)$, the $i$-th block using the time variable $\tau_i$ (the paper's abbreviation (43) drops the operators; they are explicit here).
--   - `partialIter f i w` is $\partial^w f/\partial\tau_i^w$ and `mixedPartial f w` $=\partial^{w_1}_{\tau_1}(\partial^{w_2}_{\tau_2}(\cdots\partial^{w_m}_{\tau_m}f))$.
-- source:
--   arXiv:1901.00564v2, p. 2 (spectral norm); Supplementary Material Eqs. (38)-(39), p. S6 (PDF 13); Eqs. (42)-(44), p. S7 (PDF 14)

import Mathlib

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator

/-!
# Operators, the spectral norm, `e^{−itX}`, `Ad`, `ad` and mixed partial derivatives

Childs and Su, *Nearly optimal lattice simulation by product formulas*, arXiv:1901.00564v2,
p. 2 (spectral norm), Supplementary Material Eqs. (38)-(39), p. S6 (PDF 13), and Eqs. (42)-(44),
p. S7 (PDF 14).

Operators on a finite-dimensional Hilbert space are complex square matrices `Matrix ι ι ℂ`
indexed by a finite type `ι`. Every norm `‖·‖` on matrices in this mission is the **spectral
norm** (the ℓ² operator norm), supplied by the scoped instances of
`Matrix.Norms.L2Operator`; it is never Mathlib's entrywise sup norm. Derivatives and integrals of
operator-valued functions are taken in this normed space (all norms on a finite-dimensional space
give the same topology).
-/

noncomputable section

namespace LatticeTrotter

open NormedSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `U X t = e^{−itX}`, the evolution under the (time-independent) operator `X` for time `t`. -/
def U (X : Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  exp ((-(Complex.I * (t : ℂ))) • X)

/-- `Ad_G(Y) = G Y G⁻¹` (Eq. (38)); `G⁻¹` is the matrix inverse (used only for invertible `G`,
in this mission always a matrix exponential). -/
def Ad (G Y : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  G * Y * G⁻¹

/-- `ad_X(Y) = [X, Y] = XY − YX` (Eq. (39)). -/
def ad (X Y : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  X * Y - Y * X

/-- `Ad_{e^{τX}}(Y) = e^{τX} Y e^{−τX}` for real `τ`. -/
def AdExp (X : Matrix ι ι ℂ) (τ : ℝ) (Y : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Ad (exp ((τ : ℂ) • X)) Y

/-- Composition of a list of maps on operators, the head of the list outermost:
`compList [f₁, f₂, …, f_m] = f₁ ∘ f₂ ∘ ⋯ ∘ f_m` (`id` for the empty list). -/
def compList (fs : List (Matrix ι ι ℂ → Matrix ι ι ℂ)) : Matrix ι ι ℂ → Matrix ι ι ℂ :=
  fs.foldr (· ∘ ·) id

/-- The partial derivative of order `w` in the coordinate `i` of a function of `τ ∈ ℝ^m`:
`(∂^w/∂τ_i^w f)(τ)`, the `w`-th derivative of `x ↦ f(τ₁, …, τ_{i−1}, x, τ_{i+1}, …, τ_m)`
at `x = τ_i`. -/
def partialIter {m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Fin m → ℝ) → E) (i : Fin m) (w : ℕ) : (Fin m → ℝ) → E :=
  fun τ => iteratedDeriv w (fun x => f (Function.update τ i x)) (τ i)

/-- The mixed partial derivative `∂^{w₁+⋯+w_m}/∂τ₁^{w₁}⋯∂τ_m^{w_m} f`, computed as
`∂^{w₁}_{τ₁}(∂^{w₂}_{τ₂}(⋯ ∂^{w_m}_{τ_m} f))`. -/
def mixedPartial {m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Fin m → ℝ) → E) (w : Fin m → ℕ) : (Fin m → ℝ) → E :=
  (List.finRange m).foldr (fun i g => partialIter g i (w i)) f

/-- The operator of Eq. (42) (unabbreviated form of (43)):
`Ad_{e^{τ₁X₁₁}} ⋯ Ad_{e^{τ₁X_{1γ₁}}} ad_{Y₁₁} ⋯ ad_{Y_{1δ₁}} ⋯
 Ad_{e^{τ_mX_{m1}}} ⋯ Ad_{e^{τ_mX_{mγ_m}}} ad_{Y_{m1}} ⋯ ad_{Y_{mδ_m}} (Z)`,
block `i` using the time variable `τ_i` (the leftmost map is outermost). -/
def adjRep {m : ℕ} (γ δ : Fin m → ℕ) (X : (i : Fin m) → Fin (γ i) → Matrix ι ι ℂ)
    (Y : (i : Fin m) → Fin (δ i) → Matrix ι ι ℂ) (Z : Matrix ι ι ℂ) (τ : Fin m → ℝ) :
    Matrix ι ι ℂ :=
  compList (List.ofFn fun i : Fin m =>
    compList (List.ofFn fun j : Fin (γ i) => AdExp (X i j) (τ i)) ∘
      compList (List.ofFn fun j : Fin (δ i) => ad (Y i j))) Z

end LatticeTrotter


