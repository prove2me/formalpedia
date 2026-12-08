-- Prove2me | Definitions.hex_0f.hex_d2.Def_SpectralAmpFQ_Grid
-- name    : SpectralAmpFQ_Grid
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:28:08.924776+00:00
-- url     : https://prove2.me/theorems/0fd22efc-9a64-5bf2-850e-ceae198fa56e
-- title:
--   Plane-wave momentum grid $G$, $G_0$, wave vectors $k_p$, weights $C_\nu$, $\lambda_{\mathrm{out}}$ and grid spacing $\Delta$
-- statement:
--   Cubic unit cell of volume $\Omega>0$ and $N$ plane waves with $n=N^{1/3}$ odd.
--
--   - $G=[-\tfrac{n-1}{2},\tfrac{n-1}{2}]^3\cap\mathbb Z^3$ (Eq. (9)) and $G_0=[-(n-1),n-1]^3\setminus\{(0,0,0)\}$ (Eq. (10)).
--   - $B=[-\tfrac{3(n-1)}{2},\tfrac{3(n-1)}{2}]^3\cap\mathbb Z^3\supseteq G-G_0$, used only as the codomain of the rectangular operators $\tilde X_{j,\nu}$.
--   - $k_p=2\pi p/\Omega^{1/3}$ (Eq. (9)), $\|k_p\|^2$, and $k_p\cdot R$ for $R\in\mathbb R^3$.
--   - $C_\nu=2\pi/(\Omega\|k_\nu\|^2)$ (Eq. (30), first form), $\lambda_{\mathrm{out}}=\sum_{\nu\in G_0}C_\nu$ (Eq. (32)), $\lambda_\nu=\sum_{\nu\in G_0}\|\nu\|^{-2}$ (Eq. (21)).
--   - $\Delta^{-1}=(N/\Omega)^{1/3}=n/\Omega^{1/3}$ and $\Delta=\Omega^{1/3}/n$ (Eq. (12)).
--
--   **Formalization Note** $\Omega^{1/3}$ is the real power `Ω ^ (1/3 : ℝ)`, used only with $\Omega>0$. $C_\nu$ is only summed over $\nu\in G_0$, where $\|k_\nu\|>0$.
-- source:
--   arXiv:2607.15358v1, Eqs. (9)-(12), p. 4; Eqs. (21), p. 5; Eqs. (30), (32), p. 6

import Mathlib

set_option autoImplicit false

noncomputable section

/-!
# Plane-wave momentum grid of a cubic cell

Dutkiewicz et al., *Spectral amplification for ground-state energy estimation of electronic
structure in first quantization*, arXiv:2607.15358v1, Eqs. (9)-(12), (21), (30), (32), p. 4-6.

* `n` stands for `N^{1/3}` (`N` plane waves, `N^{1/3}` odd), `Ω > 0` is the cell volume.
* `gridG n = G = [-(n-1)/2, (n-1)/2]³ ∩ ℤ³` (Eq. (9)),
  `gridG0 n = G₀ = [-(n-1), n-1]³ \ {(0,0,0)}` (Eq. (10)).
* `gridB n = [-3(n-1)/2, 3(n-1)/2]³ ∩ ℤ³` is a box containing `G - G₀`; it only serves as the
  codomain of the rectangular operators `X̃_{j,ν}` (Eq. (29)), which map `|p⟩` to `|p - ν⟩` with
  `p - ν ∉ G`.
* `kvec Ω p = k_p = 2π p / Ω^{1/3}` (Eq. (9)), `kSq Ω p = ‖k_p‖²`, `kdot Ω p R = k_p · R`.
* `Cnu Ω ν = C_ν = 2π / (Ω ‖k_ν‖²)` (Eq. (30)), `lamOut n Ω = λ_out = Σ_{ν ∈ G₀} C_ν` (Eq. (32)),
  `lamNu n = λ_ν = Σ_{ν ∈ G₀} 1/‖ν‖²` (Eq. (21)).
* `invSpacing n Ω = Δ⁻¹ = (N/Ω)^{1/3} = n / Ω^{1/3}` (Eq. (12)), `spacing n Ω = Δ = Ω^{1/3} / n`.
-/

namespace SpectralAmpFQ

/-- Integer momentum labels `p ∈ ℤ³`. -/
abbrev Mom := Fin 3 → ℤ

/-- The cube `[-r, r]³ ∩ ℤ³`. -/
def box (r : ℤ) : Finset Mom := Fintype.piFinset fun _ => Finset.Icc (-r) r

/-- `G = [-(N^{1/3}-1)/2, (N^{1/3}-1)/2]³ ∩ ℤ³` (Eq. (9)), `n = N^{1/3}` (odd). -/
def gridG (n : ℕ) : Finset Mom := box (((n : ℤ) - 1) / 2)

/-- `G₀ = [-(N^{1/3}-1), N^{1/3}-1]³ \ {(0,0,0)}` (Eq. (10)), the nonzero differences of `G`. -/
def gridG0 (n : ℕ) : Finset Mom := (box ((n : ℤ) - 1)).erase 0

/-- A box `[-3(n-1)/2, 3(n-1)/2]³ ∩ ℤ³ ⊇ G - G₀`, used as the codomain of `X̃_{j,ν}`. -/
def gridB (n : ℕ) : Finset Mom := box (3 * (((n : ℤ) - 1) / 2))

/-- `Ω^{1/3}` (real power; used only with `Ω > 0`). -/
def cbrtVol (Ω : ℝ) : ℝ := Ω ^ ((1 : ℝ) / 3)

/-- `‖ν‖²` for an integer vector `ν ∈ ℤ³`. -/
def sqNorm (p : Mom) : ℝ := ∑ w, ((p w : ℝ)) ^ 2

/-- `k_p = 2π p / Ω^{1/3}` (Eq. (9)). -/
def kvec (Ω : ℝ) (p : Mom) : Fin 3 → ℝ := fun w => 2 * Real.pi * (p w : ℝ) / cbrtVol Ω

/-- `‖k_p‖²`. -/
def kSq (Ω : ℝ) (p : Mom) : ℝ := ∑ w, (kvec Ω p w) ^ 2

/-- `k_p · R` for a position `R ∈ ℝ³`. -/
def kdot (Ω : ℝ) (p : Mom) (R : Fin 3 → ℝ) : ℝ := ∑ w, kvec Ω p w * R w

/-- `C_ν = 2π / (Ω ‖k_ν‖²)` (Eq. (30), first form). -/
def Cnu (Ω : ℝ) (ν : Mom) : ℝ := 2 * Real.pi / (Ω * kSq Ω ν)

/-- `λ_out = Σ_{ν ∈ G₀} C_ν` (Eq. (32)). -/
def lamOut (n : ℕ) (Ω : ℝ) : ℝ := ∑ ν ∈ gridG0 n, Cnu Ω ν

/-- `λ_ν = Σ_{ν ∈ G₀} 1/‖ν‖²` (Eq. (21)). -/
def lamNu (n : ℕ) : ℝ := ∑ ν ∈ gridG0 n, 1 / sqNorm ν

/-- Inverse grid spacing `Δ⁻¹ = (N/Ω)^{1/3} = N^{1/3}/Ω^{1/3}` (Eq. (12)). -/
def invSpacing (n : ℕ) (Ω : ℝ) : ℝ := (n : ℝ) / cbrtVol Ω

/-- Grid spacing `Δ = Ω^{1/3}/N^{1/3}` (Eq. (12)). -/
def spacing (n : ℕ) (Ω : ℝ) : ℝ := cbrtVol Ω / (n : ℝ)

end SpectralAmpFQ


