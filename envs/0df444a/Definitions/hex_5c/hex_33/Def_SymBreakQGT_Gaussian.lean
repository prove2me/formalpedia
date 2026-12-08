-- Prove2me | Definitions.hex_5c.hex_33.Def_SymBreakQGT_Gaussian
-- name    : SymBreakQGT_Gaussian
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:03:09.119583+00:00
-- url     : https://prove2.me/theorems/5c338fe4-ccda-5f97-a966-8dc2540d1de4
-- title:
--   Multi-mode Fock space, displacement D(z), Gaussian states, Gaussian shift models, Gaussian channels (X, Y, l) and F^{f_q}_{Φ,C} (G.34)
-- statement:
--   # Multi-mode Fock space, displacement operators, Gaussian states, Gaussian shift models and
--   # Gaussian channels
--
--   Yamaguchi–Tajima, arXiv:2609.11926v3, Appendices F-G, Eqs. (F.1)-(F.9), (G.1)-(G.8), (G.34)
--   (SM pp. 30-33, PDF 40-43), and Eqs. (I.39)-(I.41) (SM pp. 47-48, PDF 57-58).
--
--   Operators on the `|M|`-mode Fock space are coefficient arrays in the number basis
--   `|n⟩ = ⊗_j |n_j⟩`, `n : M → ℕ` (no energy cutoff); trace class, density operators, the trace norm
--   `traceSize` and quantum channels on trace-class operators (`IsTraceClassChannel`: linear on the
--   trace class, and every finite amplification maps states to states) are the published
--   `QAlgorithms.Papers.Independent.Dependency50.P33` notions. The single-mode displacement
--   `⟨m|D(z)|n⟩`, `D(z) = exp(z a† − z̄ a)`, is the published `Dependency50.P39.displacementMatrix`.
--
--   * `dispMat z` — `D(z) = ⊗_j exp(z_j a_j† − z̄_j a_j)` (G.1), (I.46).
--   * `opConj A X = A X A†` (infinite matrix products as `tsum`s); `dispState z Φ = D(z) Φ D(z)† = Φ_z`
--     (G.5).
--   * Quadratures `r = (x_1, p_1, …)` are indexed by `M × Fin 2` (`0 = x`, `1 = p`), with
--     `a_j = (x_j + i p_j)/√2`, so `e^{i ξᵀ r} = D(z(ξ))`, `z_j = (−ξ_{p_j} + i ξ_{x_j})/√2`
--     (`weylMat ξ`), and `Ω = ⊕ [[0,1],[−1,0]]` (F.2) is `symplecticForm M`.
--   * `charFn ρ ξ = Tr(ρ e^{iξᵀr})`.
--   * `gaussState σ m` — the Gaussian state with first moments `m` and covariance matrix
--     `σ_ij = Tr(Φ{r_i − m_i, r_j − m_j})` (F.3): the operator whose characteristic function is
--     `exp(i ξᵀ m − ¼ ξᵀ σ ξ)`, given entrywise by the Weyl inversion formula
--     `Φ = (2π)^{−|M|} ∫ χ(ξ) e^{−iξᵀr} d^{2|M|}ξ`. `IsPhysicalCov σ` — `σ` real symmetric with
--     `σ + iΩ ≥ 0` (F.6).
--   * `IsGaussianChannel E X Y l` — (F.8)-(F.9): a channel with `Y = Yᵀ`, `Y + i(Ω' − XΩXᵀ) ≥ 0`, acting
--     on characteristic functions by `χ_{E(ρ)}(ξ) = χ_ρ(Xᵀξ) exp(i ξᵀ l − ¼ ξᵀ Y ξ)`, i.e.
--     `m ↦ Xm + l`, `σ ↦ XσXᵀ + Y` on Gaussian states.
--   * `gaussFqQFI σ K q = 2 Kᵀ (σ − itΩ)⁻¹ K`, `t = 2q − 1`: the f_q-QFI of the Gaussian shift model
--     `G(Φ, C)` with `K = realK C` (G.8), (G.34).
--   * `thermalFock w = ⊗_j (1 − w_j) Σ_n w_j^n |n⟩⟨n|` — the product of single-mode thermal states with
--     `w_j = e^{−β_j}` (I.40); `w_j = 0` is the vacuum (`0^0 = 1`).
-- source:
--   K. Yamaguchi, H. Tajima, Quantifying Symmetry Breaking with Metric Adjusted Quantum Geometric Tensors, arXiv:2609.11926v3, Appendices F-G, SM pp. 30-33; Eqs. (I.39)-(I.41)

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_27.hex_8c.Def_QAlgorithms_Papers_Independent_Dependency50_P39
import Definitions.hex_fb.hex_c2.Def_SymBreakQGT_SDP

/-!
# Multi-mode Fock space, displacement operators, Gaussian states, Gaussian shift models and
# Gaussian channels

Yamaguchi–Tajima, arXiv:2609.11926v3, Appendices F-G, Eqs. (F.1)-(F.9), (G.1)-(G.8), (G.34)
(SM pp. 30-33, PDF 40-43), and Eqs. (I.39)-(I.41) (SM pp. 47-48, PDF 57-58).

Operators on the `|M|`-mode Fock space are coefficient arrays in the number basis
`|n⟩ = ⊗_j |n_j⟩`, `n : M → ℕ` (no energy cutoff); trace class, density operators, the trace norm
`traceSize` and quantum channels on trace-class operators (`IsTraceClassChannel`: linear on the
trace class, and every finite amplification maps states to states) are the published
`QAlgorithms.Papers.Independent.Dependency50.P33` notions. The single-mode displacement
`⟨m|D(z)|n⟩`, `D(z) = exp(z a† − z̄ a)`, is the published `Dependency50.P39.displacementMatrix`.

* `dispMat z` — `D(z) = ⊗_j exp(z_j a_j† − z̄_j a_j)` (G.1), (I.46).
* `opConj A X = A X A†` (infinite matrix products as `tsum`s); `dispState z Φ = D(z) Φ D(z)† = Φ_z`
  (G.5).
* Quadratures `r = (x_1, p_1, …)` are indexed by `M × Fin 2` (`0 = x`, `1 = p`), with
  `a_j = (x_j + i p_j)/√2`, so `e^{i ξᵀ r} = D(z(ξ))`, `z_j = (−ξ_{p_j} + i ξ_{x_j})/√2`
  (`weylMat ξ`), and `Ω = ⊕ [[0,1],[−1,0]]` (F.2) is `symplecticForm M`.
* `charFn ρ ξ = Tr(ρ e^{iξᵀr})`.
* `gaussState σ m` — the Gaussian state with first moments `m` and covariance matrix
  `σ_ij = Tr(Φ{r_i − m_i, r_j − m_j})` (F.3): the operator whose characteristic function is
  `exp(i ξᵀ m − ¼ ξᵀ σ ξ)`, given entrywise by the Weyl inversion formula
  `Φ = (2π)^{−|M|} ∫ χ(ξ) e^{−iξᵀr} d^{2|M|}ξ`. `IsPhysicalCov σ` — `σ` real symmetric with
  `σ + iΩ ≥ 0` (F.6).
* `IsGaussianChannel E X Y l` — (F.8)-(F.9): a channel with `Y = Yᵀ`, `Y + i(Ω' − XΩXᵀ) ≥ 0`, acting
  on characteristic functions by `χ_{E(ρ)}(ξ) = χ_ρ(Xᵀξ) exp(i ξᵀ l − ¼ ξᵀ Y ξ)`, i.e.
  `m ↦ Xm + l`, `σ ↦ XσXᵀ + Y` on Gaussian states.
* `gaussFqQFI σ K q = 2 Kᵀ (σ − itΩ)⁻¹ K`, `t = 2q − 1`: the f_q-QFI of the Gaussian shift model
  `G(Φ, C)` with `K = realK C` (G.8), (G.34).
* `thermalFock w = ⊗_j (1 − w_j) Σ_n w_j^n |n⟩⟨n|` — the product of single-mode thermal states with
  `w_j = e^{−β_j}` (I.40); `w_j = 0` is the vacuum (`0^0 = 1`).
-/

noncomputable section

open Matrix MeasureTheory
open scoped ComplexOrder ENNReal

namespace SymBreakQGT

open QAlgorithms.Papers.Independent

variable {M : Type} [Fintype M] [DecidableEq M]

/-- The multi-mode displacement operator `D(z) = ⊗_j exp(z_j a_j† − z̄_j a_j)` in the number basis
(G.1), (I.46). -/
def dispMat (z : M → ℂ) : Matrix (M → ℕ) (M → ℕ) ℂ :=
  Matrix.of fun x y => ∏ j, Dependency50.P39.displacementMatrix (z j) (x j) (y j)

/-- `A X A†` for infinite coefficient arrays. -/
def opConj {I : Type} (A X : Matrix I I ℂ) : Matrix I I ℂ :=
  Matrix.of fun x y => ∑' a, ∑' b, A x a * X a b * star (A y b)

/-- The displaced state `Φ_z = D(z) Φ D(z)†` (G.5). -/
def dispState (z : M → ℂ) (Φ : Matrix (M → ℕ) (M → ℕ) ℂ) : Matrix (M → ℕ) (M → ℕ) ℂ :=
  opConj (dispMat z) Φ

/-- The complex amplitude `z(ξ)` with `e^{i ξᵀ r} = D(z(ξ))`: `z_j = (−ξ_{p_j} + i ξ_{x_j})/√2`. -/
def ampOfQuad (ξ : M × Fin 2 → ℝ) : M → ℂ :=
  fun j => ((-(ξ (j, 1)) : ℂ) + Complex.I * (ξ (j, 0) : ℂ)) / (Real.sqrt 2 : ℂ)

/-- The Weyl operator `e^{i ξᵀ r}`. -/
def weylMat (ξ : M × Fin 2 → ℝ) : Matrix (M → ℕ) (M → ℕ) ℂ := dispMat (ampOfQuad ξ)

/-- The characteristic function `χ_ρ(ξ) = Tr(ρ e^{i ξᵀ r})`. -/
def charFn (ρ : Matrix (M → ℕ) (M → ℕ) ℂ) (ξ : M × Fin 2 → ℝ) : ℂ :=
  ∑' x, ∑' y, ρ x y * weylMat ξ y x

/-- The Gaussian characteristic function `exp(i ξᵀ m − ¼ ξᵀ σ ξ)`. -/
def gaussChar (σ : Matrix (M × Fin 2) (M × Fin 2) ℝ) (m : M × Fin 2 → ℝ) (ξ : M × Fin 2 → ℝ) : ℂ :=
  Complex.exp (Complex.I * (ξ ⬝ᵥ m : ℝ) - ((ξ ⬝ᵥ (σ *ᵥ ξ)) / 4 : ℝ))

/-- The Gaussian state with first moments `m` and covariance matrix `σ` (F.3): the operator with
characteristic function `gaussChar σ m`, by the Weyl inversion formula
`Φ = (2π)^{−|M|} ∫ χ(ξ) e^{−iξᵀr} d^{2|M|}ξ` (entrywise in the number basis). -/
def gaussState (σ : Matrix (M × Fin 2) (M × Fin 2) ℝ) (m : M × Fin 2 → ℝ) :
    Matrix (M → ℕ) (M → ℕ) ℂ :=
  Matrix.of fun x y =>
    ((2 * Real.pi) ^ Fintype.card M : ℂ)⁻¹ * ∫ ξ, gaussChar σ m ξ * weylMat (-ξ) x y

/-- A physical covariance matrix: real symmetric with `σ + iΩ ≥ 0` (F.6). -/
def IsPhysicalCov (σ : Matrix (M × Fin 2) (M × Fin 2) ℝ) : Prop :=
  σᵀ = σ ∧ (σ.map (fun x => (x : ℂ)) +
    Complex.I • (symplecticForm M).map (fun x => (x : ℂ))).PosSemidef

/-- `Φ` is the Gaussian state with covariance `σ` (physical) and first moments `m`. -/
def IsGaussianState (Φ : Matrix (M → ℕ) (M → ℕ) ℂ) (σ : Matrix (M × Fin 2) (M × Fin 2) ℝ)
    (m : M × Fin 2 → ℝ) : Prop :=
  IsPhysicalCov σ ∧ Φ = gaussState σ m

/-- A Gaussian channel `E_G = (X, Y, l)` from `|M|` to `|M'|` modes (F.8)-(F.9): a quantum channel
on trace-class operators with `Y = Yᵀ`, `Y + i(Ω' − XΩXᵀ) ≥ 0`, acting on characteristic
functions by `χ_{E(ρ)}(ξ) = χ_ρ(Xᵀ ξ) exp(i ξᵀ l − ¼ ξᵀ Y ξ)`. -/
def IsGaussianChannel {M' : Type} [Fintype M'] [DecidableEq M']
    (E : Matrix (M → ℕ) (M → ℕ) ℂ → Matrix (M' → ℕ) (M' → ℕ) ℂ)
    (X : Matrix (M' × Fin 2) (M × Fin 2) ℝ) (Y : Matrix (M' × Fin 2) (M' × Fin 2) ℝ)
    (l : M' × Fin 2 → ℝ) : Prop :=
  Dependency50.P33.IsTraceClassChannel E ∧ Yᵀ = Y ∧
    (Y.map (fun x => (x : ℂ)) + Complex.I • (symplecticForm M' - X * symplecticForm M * Xᵀ).map
      (fun x => (x : ℂ))).PosSemidef ∧
    ∀ ρ, Dependency50.P33.IsDensity ρ → ∀ ξ : M' × Fin 2 → ℝ,
      charFn (E ρ) ξ = charFn ρ (Xᵀ *ᵥ ξ) * Complex.exp (Complex.I * (ξ ⬝ᵥ l : ℝ) -
        ((ξ ⬝ᵥ (Y *ᵥ ξ)) / 4 : ℝ))

/-- The f_q-QFI of the Gaussian shift model `G(Φ, C)`, `F^{f_q}_{Φ,C} = 2 Kᵀ (σ − itΩ)⁻¹ K`,
`t = 2q − 1` (G.34), for the covariance `σ` of `Φ` and `K = realK C` (G.8). -/
def gaussFqQFI {ι : Type*} (σ : Matrix (M × Fin 2) (M × Fin 2) ℝ) (K : Matrix (M × Fin 2) ι ℝ)
    (q : ℝ) : Matrix ι ι ℂ :=
  (2 : ℂ) • ((K.map (fun x => (x : ℂ)))ᵀ *
    (σ.map (fun x => (x : ℂ)) - (Complex.I * ((2 * q - 1 : ℝ) : ℂ)) •
      (symplecticForm M).map (fun x => (x : ℂ)))⁻¹ * K.map (fun x => (x : ℂ)))

/-- The product of single-mode thermal states `⊗_j (1 − w_j) Σ_n w_j^n |n⟩⟨n|` with
`w_j = e^{−β_j}` (I.40), (I.43); `w_j = 0` gives the vacuum `|0⟩⟨0|`. -/
def thermalFock (w : M → ℝ) : Matrix (M → ℕ) (M → ℕ) ℂ :=
  Matrix.diagonal fun x => ∏ j, (((1 - w j) * w j ^ x j : ℝ) : ℂ)

end SymBreakQGT


