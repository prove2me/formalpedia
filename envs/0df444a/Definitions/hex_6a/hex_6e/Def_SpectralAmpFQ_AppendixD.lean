-- Prove2me | Definitions.hex_6a.hex_6e.Def_SpectralAmpFQ_AppendixD
-- name    : SpectralAmpFQ_AppendixD
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:30:19.21043+00:00
-- url     : https://prove2.me/theorems/6a6edf6a-3010-55cd-8a2e-f5598ad08b62
-- title:
--   Appendix D.2 operators $T_w$, $U$, $A$, $Y$, $H^{(0)}$, $H^{(1)}$, $\beta^{(0)}$, $\beta^{(1)}$ and the shift (D43) (corrected: sign of $A$, phase in (D42))
-- statement:
--   Single-electron operators on $\mathbb C^G$, with $|G_0|$ the number of points of $G_0$.
--
--   *Single nucleus of charge $Z$.*
--   - $T^{(0)}=\tfrac12\sum_p\|k_p\|^2|p\rangle\langle p|$ (D17).
--   - $U^{(0)}=-\frac{4\pi Z}{\Omega}\sum_{\nu\in G_0}\|k_\nu\|^{-2}\sum_{p:\,p-\nu\in G}|p-\nu\rangle\langle p|$ (D18), and $H^{(0)}=T^{(0)}+U^{(0)}$ (D16).
--   - $T_w=\frac1{\sqrt2}\sum_pk_{p,w}|p\rangle\langle p|$ (D19).
--   - $U_{\nu,w}=\frac{4\sqrt2\pi Z}{\Omega}\frac{k_{\nu,w}}{\|k_\nu\|^4}\sum_{p:\,p-\nu\in G}|p-\nu\rangle\langle p|$ (D20).
--   - $A_{\nu,w}=\frac1{\sqrt{|G_0|}}T_w\,\mathbf{+}\,\sqrt{|G_0|}U_{\nu,w}$. **Sign-corrected**: (D21) prints $-$.
--   - $Y_\nu=\sqrt{|G_0|}\frac{4\sqrt2\pi Z}{\Omega}\frac1{\|k_\nu\|^3}\sum_{p:\,p-\nu\notin G}|p\rangle\langle p|$ (D28).
--   - $\beta^{(0)}=|G_0|\frac{32\pi^2Z^2}{\Omega^2}\sum_{\nu\in G_0}\|k_\nu\|^{-6}$ (D30).
--
--   *Nuclei $\zeta_\ell$ at $R_\ell$, positive weights $w_\ell$.*
--   - $U^{(1)}=-\frac{4\pi}{\Omega}\sum_\ell\sum_\nu\zeta_\ell\frac{e^{-ik_\nu\cdot R_\ell}}{\|k_\nu\|^2}\sum_{p:\,p-\nu\in G}|p-\nu\rangle\langle p|$ (D33), and $H^{(1)}=T^{(0)}+U^{(1)}$ (D31)-(D32).
--   - $U_{\ell,\nu,w}=\zeta_\ell e^{-ik_\nu\cdot R_\ell}\frac{4\sqrt2\pi}{\Omega}\frac{k_{\nu,w}}{\|k_\nu\|^4}\sum_{p:\,p-\nu\in G}|p-\nu\rangle\langle p|$ (D35).
--   - $A_{\ell,\nu,w}=\sqrt{w_\ell/|G_0|}\,T_w\,\mathbf{+}\,\sqrt{|G_0|/w_\ell}\,U_{\ell,\nu,w}$. **Sign-corrected**: (D34) prints $-$.
--   - $Y_{\ell,\nu}=\sqrt{|G_0|/w_\ell}\,\zeta_\ell\frac{4\sqrt2\pi}{\Omega}\frac1{\|k_\nu\|^3}\sum_{p:\,p-\nu\notin G}|p\rangle\langle p|$ (D36).
--   - $\beta^{(1)}=|G_0|\frac{32\pi^2}{\Omega^2}\sum_\nu\|k_\nu\|^{-6}\sum_\ell\zeta_\ell^2/w_\ell$ (D38).
--
--   *Many electrons ((D41)-(D43)).*
--   - $A_{j,\ell,\nu,w}$ is $A_{\ell,\nu,w}$ acting on electron $j$, with the weights $w_\ell=\zeta_\ell/Z_{\mathrm{tot}}$ of (D39) and the phase $e^{+ik_\nu\cdot R_\ell}$ of Eq. (7). Equivalently, it is $A_{\ell,\nu,w}$ built for the nuclei at $-R_\ell$. **Phase-corrected**: (D35) carries $e^{-ik_\nu\cdot R_\ell}$, which does not reproduce $U$ of Eq. (7). $Y_{j,\ell,\nu}$ is defined in the same way.
--   - $\beta=|G_0|\eta\frac{32\pi^2Z_{\mathrm{tot}}^2}{\Omega^2}\sum_\nu\|k_\nu\|^{-6}+\frac{\eta}{2\pi\Omega^{1/3}}\sum_\nu\|\nu\|^{-2}$ (D43).
--
--   **Formalization Note** The two corrections are needed for (D29), (D37) and (D42) to hold. The evidence is in the milestones `eq_D29_D30_single_nucleus_sos` and `eq_D42_D43_full_sos`. For $N^{1/3}=1$, $G_0=\emptyset$ and every sum over $G_0$ vanishes, so $1/\sqrt{|G_0|}=0$ never matters.
-- source:
--   arXiv:2607.15358v1, Appendix D.2, Eqs. (D16)-(D21), (D28), (D30)-(D36), (D38), (D41)-(D43), pp. 34-36

import Mathlib
import Definitions.hex_06.hex_8a.Def_SpectralAmpFQ_SOS

set_option autoImplicit false

noncomputable section

/-!
# Appendix D.2: the factorized sum of squares of T + U

arXiv:2607.15358v1, Eqs. (D16)-(D21), (D28), (D30)-(D36), (D38), (D41)-(D43), p. 34-36.
Single-electron operators act on `ℂ^G` (`Matrix (gridG n) (gridG n) ℂ`); `|G₀|` is
`(gridG0 n).card`; `‖k_ν‖ʳ` is `(√‖k_ν‖²)^r`.

Single nucleus of charge `Z`:
* `T0 = T^{(0)} = T^{(1)} = ½ Σ_{p ∈ G} ‖k_p‖² |p⟩⟨p|` (D17), (D32)
* `U0 = U^{(0)} = -(4πZ/Ω) Σ_{ν ∈ G₀} ‖k_ν‖⁻² Σ_{p ∈ G : p-ν ∈ G} |p-ν⟩⟨p|` (D18), `H0 = T0 + U0` (D16)
* `Tw w = T_w = (1/√2) Σ_p k_{p,w} |p⟩⟨p|` (D19)
* `Uvw = U_{ν,w} = (4√2 π Z / Ω) (k_{ν,w} / ‖k_ν‖⁴) Σ_{p : p-ν ∈ G} |p-ν⟩⟨p|` (D20)
* `Avw = A_{ν,w} = T_w / √|G₀| + √|G₀| U_{ν,w}` — **sign-corrected**: (D21) prints `-` (see the
  milestone `eq_D29_D30_single_nucleus_sos`)
* `Ynu = Y_ν = √|G₀| (4√2 π Z / Ω) ‖k_ν‖⁻³ Σ_{p : p-ν ∉ G} |p⟩⟨p|` (D28)
* `beta0 = β^{(0)} = |G₀| (32π² Z² / Ω²) Σ_{ν ∈ G₀} ‖k_ν‖⁻⁶` (D30)

Nuclei `ℓ` (charges `ζ_ℓ`, positions `R_ℓ`), positive weights `w_ℓ` (`wt`):
* `U1 = U^{(1)} = -(4π/Ω) Σ_ℓ Σ_ν ζ_ℓ e^{-i k_ν·R_ℓ} ‖k_ν‖⁻² Σ_{p : p-ν ∈ G} |p-ν⟩⟨p|` (D33),
  `H1 = T0 + U1` (D31)
* `Ulvw = U_{ℓ,ν,w} = ζ_ℓ e^{-i k_ν·R_ℓ} (4√2 π / Ω) (k_{ν,w}/‖k_ν‖⁴) Σ_{p : p-ν ∈ G} |p-ν⟩⟨p|` (D35)
* `Alvw = A_{ℓ,ν,w} = √(w_ℓ/|G₀|) T_w + √(|G₀|/w_ℓ) U_{ℓ,ν,w}` — **sign-corrected** ((D34) prints `-`)
* `Ylnu = Y_{ℓ,ν} = √(|G₀|/w_ℓ) ζ_ℓ (4√2 π / Ω) ‖k_ν‖⁻³ Σ_{p : p-ν ∉ G} |p⟩⟨p|` (D36)
* `beta1 = β^{(1)} = |G₀| (32π²/Ω²) Σ_ν ‖k_ν‖⁻⁶ Σ_ℓ ζ_ℓ²/w_ℓ` (D38)

Many electrons (D41)-(D43), optimal weights `w_ℓ = ζ_ℓ / Z_tot` (D39):
* `Ajlvw j ℓ ν w = A_{j,ℓ,ν,w}`: `A_{ℓ,ν,w}` on electron `j`, built for the nuclei at `-R_ℓ`, i.e.
  with the phase `e^{+i k_ν·R_ℓ}` of Eq. (7) (**phase-corrected**: (D33)/(D35) carry `e^{-i k_ν·R_ℓ}`,
  which does not reproduce `U` of Eq. (7)), and weights `ζ_ℓ / Z_tot`; `Yjlnu` likewise.
* `betaFull = β = |G₀| η (32π² Z_tot² / Ω²) Σ_ν ‖k_ν‖⁻⁶ + (η / (2π Ω^{1/3})) Σ_ν ‖ν‖⁻²` (D43).
-/

namespace SpectralAmpFQ

open Classical

/-- `|p⟩⟨p|`-diagonal indicator of `p - ν ∉ G` on `ℂ^G`. -/
def outProj (n : ℕ) (ν : Mom) : Matrix ↥(gridG n) ↥(gridG n) ℂ :=
  Matrix.diagonal fun p : ↥(gridG n) => if (p : Mom) - ν ∉ gridG n then (1 : ℂ) else 0

/-- `T^{(0)} = T^{(1)} = ½ Σ_{p ∈ G} ‖k_p‖² |p⟩⟨p|` (Eqs. (D17), (D32)). -/
def T0 (n : ℕ) (Ω : ℝ) : Matrix ↥(gridG n) ↥(gridG n) ℂ :=
  Matrix.diagonal fun p : ↥(gridG n) => ((kSq Ω p / 2 : ℝ) : ℂ)

/-- `U^{(0)} = -(4πZ/Ω) Σ_{ν ∈ G₀} ‖k_ν‖⁻² Σ_{p ∈ G : p-ν ∈ G} |p-ν⟩⟨p|` (Eq. (D18)). -/
def U0 (n : ℕ) (Ω Z : ℝ) : Matrix ↥(gridG n) ↥(gridG n) ℂ :=
  -(((4 * Real.pi * Z / Ω : ℝ) : ℂ) •
    ∑ ν ∈ gridG0 n, ((1 / kSq Ω ν : ℝ) : ℂ) • shiftOp (S := gridG n) (T := gridG n) ν)

/-- `H^{(0)} = T^{(0)} + U^{(0)}` (Eq. (D16)). -/
def H0 (n : ℕ) (Ω Z : ℝ) : Matrix ↥(gridG n) ↥(gridG n) ℂ := T0 n Ω + U0 n Ω Z

/-- `T_w = (1/√2) Σ_{p ∈ G} k_{p,w} |p⟩⟨p|` (Eq. (D19)). -/
def Tw (n : ℕ) (Ω : ℝ) (w : Fin 3) : Matrix ↥(gridG n) ↥(gridG n) ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • Matrix.diagonal fun p : ↥(gridG n) => ((kvec Ω p w : ℝ) : ℂ)

/-- `U_{ν,w} = (4√2πZ/Ω) (k_{ν,w}/‖k_ν‖⁴) Σ_{p ∈ G : p-ν ∈ G} |p-ν⟩⟨p|` (Eq. (D20)). -/
def Uvw (n : ℕ) (Ω Z : ℝ) (ν : Mom) (w : Fin 3) : Matrix ↥(gridG n) ↥(gridG n) ℂ :=
  ((4 * Real.sqrt 2 * Real.pi * Z / Ω * (kvec Ω ν w / kSq Ω ν ^ 2) : ℝ) : ℂ) •
    shiftOp (S := gridG n) (T := gridG n) ν

/-- Sign-corrected `A_{ν,w} = T_w/√|G₀| + √|G₀| U_{ν,w}` ((D21) prints `-`). -/
def Avw (n : ℕ) (Ω Z : ℝ) (ν : Mom) (w : Fin 3) : Matrix ↥(gridG n) ↥(gridG n) ℂ :=
  ((1 / Real.sqrt ((gridG0 n).card : ℝ) : ℝ) : ℂ) • Tw n Ω w
    + ((Real.sqrt ((gridG0 n).card : ℝ) : ℝ) : ℂ) • Uvw n Ω Z ν w

/-- `Y_ν = √|G₀| (4√2πZ/Ω) ‖k_ν‖⁻³ Σ_{p ∈ G : p-ν ∉ G} |p⟩⟨p|` (Eq. (D28)). -/
def Ynu (n : ℕ) (Ω Z : ℝ) (ν : Mom) : Matrix ↥(gridG n) ↥(gridG n) ℂ :=
  ((Real.sqrt ((gridG0 n).card : ℝ) * (4 * Real.sqrt 2 * Real.pi * Z / Ω) *
      (1 / Real.sqrt (kSq Ω ν) ^ 3) : ℝ) : ℂ) • outProj n ν

/-- `β^{(0)} = |G₀| (32π²Z²/Ω²) Σ_{ν ∈ G₀} ‖k_ν‖⁻⁶` (Eq. (D30)). -/
def beta0 (n : ℕ) (Ω Z : ℝ) : ℝ :=
  ((gridG0 n).card : ℝ) * (32 * Real.pi ^ 2 * Z ^ 2 / Ω ^ 2) *
    ∑ ν ∈ gridG0 n, 1 / kSq Ω ν ^ 3

/-- `U^{(1)} = -(4π/Ω) Σ_ℓ Σ_{ν ∈ G₀} ζ_ℓ e^{-i k_ν·R_ℓ} ‖k_ν‖⁻² Σ_{p : p-ν ∈ G} |p-ν⟩⟨p|`
(Eq. (D33)). -/
def U1 {L : ℕ} (n : ℕ) (Ω : ℝ) (ζ : Fin L → ℝ) (R : Fin L → Fin 3 → ℝ) :
    Matrix ↥(gridG n) ↥(gridG n) ℂ :=
  -(((4 * Real.pi / Ω : ℝ) : ℂ) •
    ∑ ℓ, ∑ ν ∈ gridG0 n,
      ((ζ ℓ : ℂ) * Complex.exp (-(Complex.I * (kdot Ω ν (R ℓ) : ℂ))) / (kSq Ω ν : ℂ)) •
        shiftOp (S := gridG n) (T := gridG n) ν)

/-- `H^{(1)} = T^{(1)} + U^{(1)}` (Eq. (D31)); `T^{(1)} = T^{(0)}` (D32). -/
def H1 {L : ℕ} (n : ℕ) (Ω : ℝ) (ζ : Fin L → ℝ) (R : Fin L → Fin 3 → ℝ) :
    Matrix ↥(gridG n) ↥(gridG n) ℂ :=
  T0 n Ω + U1 n Ω ζ R

/-- `U_{ℓ,ν,w} = ζ_ℓ e^{-i k_ν·R_ℓ} (4√2π/Ω) (k_{ν,w}/‖k_ν‖⁴) Σ_{p : p-ν ∈ G} |p-ν⟩⟨p|`
(Eq. (D35)). -/
def Ulvw {L : ℕ} (n : ℕ) (Ω : ℝ) (ζ : Fin L → ℝ) (R : Fin L → Fin 3 → ℝ) (ℓ : Fin L) (ν : Mom)
    (w : Fin 3) : Matrix ↥(gridG n) ↥(gridG n) ℂ :=
  ((ζ ℓ : ℂ) * Complex.exp (-(Complex.I * (kdot Ω ν (R ℓ) : ℂ))) *
      ((4 * Real.sqrt 2 * Real.pi / Ω * (kvec Ω ν w / kSq Ω ν ^ 2) : ℝ) : ℂ)) •
    shiftOp (S := gridG n) (T := gridG n) ν

/-- Sign-corrected `A_{ℓ,ν,w} = √(w_ℓ/|G₀|) T_w + √(|G₀|/w_ℓ) U_{ℓ,ν,w}` ((D34) prints `-`). -/
def Alvw {L : ℕ} (n : ℕ) (Ω : ℝ) (ζ : Fin L → ℝ) (R : Fin L → Fin 3 → ℝ) (wt : Fin L → ℝ)
    (ℓ : Fin L) (ν : Mom) (w : Fin 3) : Matrix ↥(gridG n) ↥(gridG n) ℂ :=
  ((Real.sqrt (wt ℓ / ((gridG0 n).card : ℝ)) : ℝ) : ℂ) • Tw n Ω w
    + ((Real.sqrt (((gridG0 n).card : ℝ) / wt ℓ) : ℝ) : ℂ) • Ulvw n Ω ζ R ℓ ν w

/-- `Y_{ℓ,ν} = √(|G₀|/w_ℓ) ζ_ℓ (4√2π/Ω) ‖k_ν‖⁻³ Σ_{p ∈ G : p-ν ∉ G} |p⟩⟨p|` (Eq. (D36)). -/
def Ylnu {L : ℕ} (n : ℕ) (Ω : ℝ) (ζ : Fin L → ℝ) (wt : Fin L → ℝ) (ℓ : Fin L) (ν : Mom) :
    Matrix ↥(gridG n) ↥(gridG n) ℂ :=
  ((Real.sqrt (((gridG0 n).card : ℝ) / wt ℓ) * ζ ℓ * (4 * Real.sqrt 2 * Real.pi / Ω) *
      (1 / Real.sqrt (kSq Ω ν) ^ 3) : ℝ) : ℂ) • outProj n ν

/-- `β^{(1)} = |G₀| (32π²/Ω²) Σ_{ν ∈ G₀} ‖k_ν‖⁻⁶ Σ_ℓ ζ_ℓ²/w_ℓ` (Eq. (D38)). -/
def beta1 {L : ℕ} (n : ℕ) (Ω : ℝ) (ζ : Fin L → ℝ) (wt : Fin L → ℝ) : ℝ :=
  ((gridG0 n).card : ℝ) * (32 * Real.pi ^ 2 / Ω ^ 2) * (∑ ν ∈ gridG0 n, 1 / kSq Ω ν ^ 3) *
    ∑ ℓ, ζ ℓ ^ 2 / wt ℓ

/-- `A_{j,ℓ,ν,w}` of (D41)-(D42): the sign-corrected `A_{ℓ,ν,w}` on electron `j`, with the
optimal weights `w_ℓ = ζ_ℓ/Z_tot` (D39) and the phase `e^{+i k_ν·R_ℓ}` of Eq. (7) (that is,
`A_{ℓ,ν,w}` built for the nuclei at `-R_ℓ`). -/
def Ajlvw {L : ℕ} (η n : ℕ) (Ω : ℝ) (ζ : Fin L → ℝ) (R : Fin L → Fin 3 → ℝ) (j : Fin η)
    (ℓ : Fin L) (ν : Mom) (w : Fin 3) : Matrix (Reg η n) (Reg η n) ℂ :=
  liftAt j (Alvw n Ω ζ (fun ℓ' => -R ℓ') (fun ℓ' => ζ ℓ' / ∑ m, ζ m) ℓ ν w)

/-- `Y_{j,ℓ,ν}` of (D41)-(D42): `Y_{ℓ,ν}` with weights `ζ_ℓ/Z_tot` on electron `j`. -/
def Yjlnu {L : ℕ} (η n : ℕ) (Ω : ℝ) (ζ : Fin L → ℝ) (j : Fin η) (ℓ : Fin L) (ν : Mom) :
    Matrix (Reg η n) (Reg η n) ℂ :=
  liftAt j (Ylnu n Ω ζ (fun ℓ' => ζ ℓ' / ∑ m, ζ m) ℓ ν)

/-- Total shift (Eq. (D43)):
`β = |G₀| η (32π² Z_tot²/Ω²) Σ_{ν ∈ G₀} ‖k_ν‖⁻⁶ + (η/(2πΩ^{1/3})) Σ_{ν ∈ G₀} ‖ν‖⁻²`. -/
def betaFull (η n : ℕ) (Ω Ztot : ℝ) : ℝ :=
  ((gridG0 n).card : ℝ) * η * (32 * Real.pi ^ 2 * Ztot ^ 2 / Ω ^ 2) *
      (∑ ν ∈ gridG0 n, 1 / kSq Ω ν ^ 3)
    + (η : ℝ) / (2 * Real.pi * cbrtVol Ω) * ∑ ν ∈ gridG0 n, 1 / sqNorm ν

end SpectralAmpFQ


