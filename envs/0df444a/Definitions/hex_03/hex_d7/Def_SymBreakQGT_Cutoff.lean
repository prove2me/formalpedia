-- Prove2me | Definitions.hex_03.hex_d7.Def_SymBreakQGT_Cutoff
-- name    : SymBreakQGT_Cutoff
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:56:05.645772+00:00
-- url     : https://prove2.me/theorems/03d72220-0ccb-53db-8fc0-39b7367528d7
-- title:
--   Smooth cutoff η (B.1), c_η (B.5), τ_{n,x} (B.6), collective observables O^{[n]} (B.7) and the Hermitian functional calculus
-- statement:
--   # Smooth cutoff `η`, the constant `c_η`, the cutoff `τ_{n,x}` and collective observables `O^{[n]}`
--
--   Yamaguchi–Tajima, arXiv:2609.11926v3, Appendix B 1, Eqs. (B.1)-(B.7) (SM p. 10, PDF 20).
--
--   * `IsCutoff η R` — (B.1): `η : ℝ → ℝ` smooth with compact support, `η(t) = t` for `|t| ≤ 1` and
--     `|η(t)| ≤ R` for all `t`, with `0 < R`.
--   * `etaHat η s = ∫ η(t) e^{−ist} dt` (B.4); `cEta η = (1/2π) ∫ |s| |η̃(s)| ds` (B.5).
--   * `tauCut η n x t = x√n η(t/(x√n))` (B.6).
--   * `hermFun f A = f(A)` — the functional calculus of a Hermitian matrix (`0` if `A` is not Hermitian).
--   * `siteOp O n k = O^{(k)} = I^{⊗(k−1)} ⊗ O ⊗ I^{⊗(n−k)}` and `siteSum O n = O^{[n]} = Σ_k O^{(k)}` (B.7).
-- source:
--   K. Yamaguchi, H. Tajima, Quantifying Symmetry Breaking with Metric Adjusted Quantum Geometric Tensors, arXiv:2609.11926v3, Appendix B 1, SM p. 10, Eqs. (B.1)-(B.7)

import Mathlib
import Definitions.hex_fc.hex_7d.Def_SymBreakQGT_Basic

/-!
# Smooth cutoff `η`, the constant `c_η`, the cutoff `τ_{n,x}` and collective observables `O^{[n]}`

Yamaguchi–Tajima, arXiv:2609.11926v3, Appendix B 1, Eqs. (B.1)-(B.7) (SM p. 10, PDF 20).

* `IsCutoff η R` — (B.1): `η : ℝ → ℝ` smooth with compact support, `η(t) = t` for `|t| ≤ 1` and
  `|η(t)| ≤ R` for all `t`, with `0 < R`.
* `etaHat η s = ∫ η(t) e^{−ist} dt` (B.4); `cEta η = (1/2π) ∫ |s| |η̃(s)| ds` (B.5).
* `tauCut η n x t = x√n η(t/(x√n))` (B.6).
* `hermFun f A = f(A)` — the functional calculus of a Hermitian matrix (`0` if `A` is not Hermitian).
* `siteOp O n k = O^{(k)} = I^{⊗(k−1)} ⊗ O ⊗ I^{⊗(n−k)}` and `siteSum O n = O^{[n]} = Σ_k O^{(k)}` (B.7).
-/

noncomputable section

open Matrix
open scoped ComplexOrder

namespace SymBreakQGT

/-- (B.1): `η` is smooth with compact support, `η(t) = t` on `[−1, 1]`, and `|η| ≤ R`, `R > 0`. -/
def IsCutoff (η : ℝ → ℝ) (R : ℝ) : Prop :=
  ContDiff ℝ ⊤ η ∧ HasCompactSupport η ∧ (∀ t, |t| ≤ 1 → η t = t) ∧ (∀ t, |η t| ≤ R) ∧ 0 < R

/-- The Fourier transform `η̃(s) = ∫ η(t) e^{−ist} dt` (B.4). -/
def etaHat (η : ℝ → ℝ) (s : ℝ) : ℂ :=
  ∫ t, (η t : ℂ) * Complex.exp (-(Complex.I * (s * t)))

/-- `c_η = (1/2π) ∫ |s| |η̃(s)| ds` (B.5). -/
def cEta (η : ℝ → ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ s, |s| * ‖etaHat η s‖

/-- The cutoff `τ_{n,x}(t) = x√n η(t/(x√n))` (B.6). -/
def tauCut (η : ℝ → ℝ) (n : ℕ) (x : ℝ) (t : ℝ) : ℝ :=
  x * Real.sqrt n * η (t / (x * Real.sqrt n))

/-- The functional calculus `f(A)` of a Hermitian matrix (`0` if `A` is not Hermitian). -/
def hermFun {d : Type} [Fintype d] [DecidableEq d] (f : ℝ → ℝ) (A : Matrix d d ℂ) :
    Matrix d d ℂ :=
  if h : A.IsHermitian then h.cfc f else 0

/-- `O^{(k)} = I^{⊗(k−1)} ⊗ O ⊗ I^{⊗(n−k)}` on `(ℂ^d)^{⊗n}` (B.7). -/
def siteOp {d : Type} [DecidableEq d] (O : Matrix d d ℂ) (n : ℕ) (k : Fin n) :
    Matrix (Fin n → d) (Fin n → d) ℂ :=
  Matrix.of fun x y => O (x k) (y k) * ∏ j ∈ Finset.univ.erase k, (if x j = y j then 1 else 0)

/-- `O^{[n]} = Σ_{k=1}^n O^{(k)}` (B.7). -/
def siteSum {d : Type} [DecidableEq d] (O : Matrix d d ℂ) (n : ℕ) :
    Matrix (Fin n → d) (Fin n → d) ℂ :=
  ∑ k, siteOp O n k

end SymBreakQGT


