-- Prove2me | Definitions.hex_06.hex_8a.Def_SpectralAmpFQ_SOS
-- name    : SpectralAmpFQ_SOS
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:29:43.008699+00:00
-- url     : https://prove2.me/theorems/068a0ec2-ccfa-525a-b8e4-e495bec6e447
-- title:
--   Sum-of-squares generators $T_{j,w}$, $\tilde V_\nu$, $\tilde X_{j,\nu}$, $V_\nu$, $X_{j,\nu}$ and the shifts $\beta$, $\beta_{\mathrm{nuc}}$
-- statement:
--   - $T_{j,w}=\frac{\sqrt2\,\pi}{\Omega^{1/3}}\sum_{p\in G}|p_w|\,|p\rangle\langle p|_j$ (Eq. (27)); here $\sqrt2\pi$ means $\sqrt2\cdot\pi$.
--   - $\tilde V_\nu=\Big(\sum_{j}\sum_{p\in G:\,p-\nu\in G}|p-\nu\rangle\langle p|_j\Big)-\sum_\ell\zeta_\ell e^{-ik_\nu\cdot R_\ell}\,\mathbb I$ (Eq. (28)).
--   - $\tilde X_{j,\nu}=\sum_{p\in G:\,p-\nu\notin G}|p-\nu\rangle\langle p|_j$ (Eq. (29)). It is rectangular: its codomain register space lets electron $j$ carry a momentum in the box $B\supseteq G-G_0$.
--   - $V_\nu=\sqrt{C_\nu}\sum_j\sum_{p\in G:\,p-\nu\in G}|p-\nu\rangle\langle p|_j$ (Eq. (D4)) and $X_{j,\nu}=\sqrt{C_\nu}\tilde X_{j,\nu}$ (Eq. (D5)).
--   - $\beta_{\mathrm{nuc}}=\sum_{\nu\in G_0}C_\nu\big|\sum_\ell\zeta_\ell e^{ik_\nu\cdot R_\ell}\big|^2$ (Eq. (33)) and $\beta=\eta\lambda_{\mathrm{out}}+\beta_{\mathrm{nuc}}$ (Eq. (31)).
--   - Jellium: $\beta^{\mathrm{jell}}=\frac{\eta}{2\pi\Omega^{1/3}}\sum_{\nu\in G_0}\|\nu\|^{-2}$ (Eq. (C2)).
--
--   **Formalization Note** $\beta$ is defined by (31)-(33), not by the sum of squares. The identity (26) is a theorem.
-- source:
--   arXiv:2607.15358v1, Eqs. (27)-(33), p. 6; Eq. (C2), p. 32; Eqs. (D4)-(D5), p. 33

import Mathlib
import Definitions.hex_71.hex_f0.Def_SpectralAmpFQ_Hamiltonian

set_option autoImplicit false

noncomputable section

/-!
# Sum-of-squares generators and the shift β

arXiv:2607.15358v1, Eqs. (27)-(33), p. 6; Appendix C, Eq. (C2), p. 32; Appendix D.1,
Eqs. (D4)-(D5), p. 33.

* `Tjw = T_{j,w} = (√2 π / Ω^{1/3}) Σ_{p ∈ G} |p_w| |p⟩⟨p|_j` (27) (`√2π` is `√2 · π`).
* `rhoMinus = Σ_ℓ ζ_ℓ e^{-i k_ν·R_ℓ}`; `Vtilde0 ν = Σ_j Σ_{p ∈ G : p-ν ∈ G} |p-ν⟩⟨p|_j`;
  `Vtilde ν = Ṽ_ν = Vtilde0 ν - (Σ_ℓ ζ_ℓ e^{-i k_ν·R_ℓ}) I` (28).
* `Xsingle ν = Σ_{p ∈ G : p-ν ∉ G} |p-ν⟩⟨p|` (single electron, from `ℂ^G` to `ℂ^B`, `B ⊇ G - G₀`)
  and `Xtilde j ν = X̃_{j,ν}` (29): it acts on electron `j`; its codomain register space has
  momenta in `B` (the other electrons keep their momenta, which lie in `G`).
* `Vnu ν = V_ν = √C_ν Vtilde0 ν` (D4), `Xjnu j ν = X_{j,ν} = √C_ν X̃_{j,ν}` (D5).
* `betaNuc = β_nuc = Σ_{ν ∈ G₀} C_ν |Σ_ℓ ζ_ℓ e^{i k_ν·R_ℓ}|²` (33),
  `shiftBeta = β = η λ_out + β_nuc` (31)-(32).
* `betaJell = (η / (2π Ω^{1/3})) Σ_{ν ∈ G₀} 1/‖ν‖²` (C2).
-/

namespace SpectralAmpFQ

open Classical

/-- `T_{j,w} = (√2 π / Ω^{1/3}) Σ_{p ∈ G} |p_w| |p⟩⟨p|_j` (Eq. (27)). -/
def Tjw (η n : ℕ) (Ω : ℝ) (j : Fin η) (w : Fin 3) : Matrix (Reg η n) (Reg η n) ℂ :=
  ((Real.sqrt 2 * Real.pi / cbrtVol Ω : ℝ) : ℂ) •
    liftAt j (Matrix.diagonal fun p : ↥(gridG n) => ((|(p : Mom) w| : ℤ) : ℂ))

/-- `Σ_ℓ ζ_ℓ e^{-i k_ν·R_ℓ}` (the nuclear term of Eq. (28)). -/
def rhoMinus {ι : Type*} [Fintype ι] (Ω : ℝ) (ζ : ι → ℝ) (R : ι → Fin 3 → ℝ) (ν : Mom) : ℂ :=
  ∑ ℓ, (ζ ℓ : ℂ) * Complex.exp (-(Complex.I * (kdot Ω ν (R ℓ) : ℂ)))

/-- `Σ_j Σ_{p ∈ G : p-ν ∈ G} |p-ν⟩⟨p|_j`. -/
def Vtilde0 (η n : ℕ) (ν : Mom) : Matrix (Reg η n) (Reg η n) ℂ :=
  ∑ j : Fin η, liftAt j (shiftOp (S := gridG n) (T := gridG n) ν)

/-- `Ṽ_ν = (Σ_j Σ_{p ∈ G : p-ν ∈ G} |p-ν⟩⟨p|_j) - Σ_ℓ ζ_ℓ e^{-i k_ν·R_ℓ} I` (Eq. (28)). -/
def Vtilde {ι : Type*} [Fintype ι] (η n : ℕ) (Ω : ℝ) (ζ : ι → ℝ) (R : ι → Fin 3 → ℝ) (ν : Mom) :
    Matrix (Reg η n) (Reg η n) ℂ :=
  Vtilde0 η n ν - rhoMinus Ω ζ R ν • (1 : Matrix (Reg η n) (Reg η n) ℂ)

/-- Single-electron `Σ_{p ∈ G : p-ν ∉ G} |p-ν⟩⟨p|`, a map `ℂ^G → ℂ^B`. -/
def Xsingle (n : ℕ) (ν : Mom) : Matrix ↥(gridB n) ↥(gridG n) ℂ :=
  fun a b => if (a : Mom) = (b : Mom) - ν ∧ (b : Mom) - ν ∉ gridG n then 1 else 0

/-- `X̃_{j,ν} = Σ_{p ∈ G : p-ν ∉ G} |p-ν⟩⟨p|_j` (Eq. (29)), rectangular. -/
def Xtilde (η n : ℕ) (j : Fin η) (ν : Mom) :
    Matrix (Fin η → ↥(gridB n)) (Reg η n) ℂ :=
  liftAt j (Xsingle n ν)

/-- `V_ν = √C_ν Σ_j Σ_{p ∈ G : p-ν ∈ G} |p-ν⟩⟨p|_j` (Eq. (D4)). -/
def Vnu (η n : ℕ) (Ω : ℝ) (ν : Mom) : Matrix (Reg η n) (Reg η n) ℂ :=
  ((Real.sqrt (Cnu Ω ν) : ℝ) : ℂ) • Vtilde0 η n ν

/-- `X_{j,ν} = √C_ν Σ_{p ∈ G : p-ν ∉ G} |p-ν⟩⟨p|_j` (Eq. (D5)). -/
def Xjnu (η n : ℕ) (Ω : ℝ) (j : Fin η) (ν : Mom) : Matrix (Fin η → ↥(gridB n)) (Reg η n) ℂ :=
  ((Real.sqrt (Cnu Ω ν) : ℝ) : ℂ) • Xtilde η n j ν

/-- `β_nuc = Σ_{ν ∈ G₀} C_ν |Σ_ℓ ζ_ℓ e^{i k_ν·R_ℓ}|²` (Eq. (33)). -/
def betaNuc {ι : Type*} [Fintype ι] (n : ℕ) (Ω : ℝ) (ζ : ι → ℝ) (R : ι → Fin 3 → ℝ) : ℝ :=
  ∑ ν ∈ gridG0 n, Cnu Ω ν * ‖∑ ℓ, (ζ ℓ : ℂ) * Complex.exp (Complex.I * (kdot Ω ν (R ℓ) : ℂ))‖ ^ 2

/-- `β = η λ_out + β_nuc` (Eqs. (31)-(33)). -/
def shiftBeta {ι : Type*} [Fintype ι] (η n : ℕ) (Ω : ℝ) (ζ : ι → ℝ) (R : ι → Fin 3 → ℝ) : ℝ :=
  (η : ℝ) * lamOut n Ω + betaNuc n Ω ζ R

/-- Jellium lower bound `β = (η / (2π Ω^{1/3})) Σ_{ν ∈ G₀} 1/‖ν‖²` (Eq. (C2)). -/
def betaJell (η n : ℕ) (Ω : ℝ) : ℝ :=
  (η : ℝ) / (2 * Real.pi * cbrtVol Ω) * ∑ ν ∈ gridG0 n, 1 / sqNorm ν

end SpectralAmpFQ


