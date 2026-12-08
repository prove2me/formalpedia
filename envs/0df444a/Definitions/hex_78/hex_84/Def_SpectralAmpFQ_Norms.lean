-- Prove2me | Definitions.hex_78.hex_84.Def_SpectralAmpFQ_Norms
-- name    : SpectralAmpFQ_Norms
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:30:08.290225+00:00
-- url     : https://prove2.me/theorems/7884192f-58ab-520f-9a4d-45eb0501681f
-- title:
--   Normalizations $\lambda_{T_{j,w}}$, $\lambda_{\mathrm{SOS}}$, $\lambda^{\mathrm{jell}}_{\mathrm{SOS}}$, $\lambda_T$ and the effective normalization $\lambda_{\mathrm{eff}}$
-- statement:
--   - The grid is $N^{1/3}=2^{n_p}-1$ (Eq. (16) and the remark after (38)).
--   - $\lambda_{T_{j,w}}=\sum_{r=0}^{n_p-2}\frac{\sqrt2\pi}{\Omega^{1/3}}2^r$ (Eq. (34), first expression).
--   - $\lambda_{\mathrm{SOS}}=\sum_{j=1}^\eta\sum_{w}\lambda^2_{T_{j,w}}+\sum_{\nu\in G_0}C_\nu\lambda^2_{\tilde V_\nu}+\sum_{j=1}^\eta\sum_{\nu\in G_0}C_\nu\lambda^2_{\tilde X_{j,\nu}}$, the defining first line of (38), with $\lambda_{\tilde V_\nu}=\eta+Z_{\mathrm{tot}}$ (35) and $\lambda_{\tilde X_{j,\nu}}=1$ (36).
--   - $\lambda^{(\mathrm{jellium})}_{\mathrm{SOS}}$ is the same sum with $\lambda_{\tilde V_\nu}=\eta$ (first line of (C1)).
--   - $\lambda_T=\frac{3\pi^2}{2}\frac{\eta(N^{1/3}-1)^2}{\Omega^{2/3}}$ (Eq. (18)).
--   - $\lambda_{\mathrm{eff}}=\sqrt{(\lambda_{\mathrm{SOS}}-E_{\mathrm{gap}})E_{\mathrm{gap}}}$ (right side of Eq. (3)) with $E_{\mathrm{gap}}=E_0+\beta$.
--
--   **Formalization Note** $\lambda_{\mathrm{SOS}}$ is defined by the first line of (38), not by its closed form. The closed form is the milestone Eqs. (34)-(38). The sum $\sum_{r=0}^{n_p-2}$ is `Finset.range (n_p - 1)`, which is empty for $n_p=1$.
-- source:
--   arXiv:2607.15358v1, Eq. (3), p. 3; Eqs. (16), (18), p. 5; Eqs. (34)-(36), (38), p. 6; Eq. (C1), p. 32

import Mathlib
import Definitions.hex_06.hex_8a.Def_SpectralAmpFQ_SOS

set_option autoImplicit false

noncomputable section

/-!
# Block-encoding normalizations λ_{T_{j,w}}, λ_SOS, λ_T and the effective normalization λ_eff

arXiv:2607.15358v1, Eqs. (2)-(3), p. 3; (16), (18), p. 5; (34)-(36), (38), p. 6; (C1), p. 32.

* `npGrid n_p = 2^{n_p} - 1`: the grid size `N^{1/3}` chosen in Eq. (16) / after (38).
* `lamTjw n_p Ω = λ_{T_{j,w}} = Σ_{r=0}^{n_p-2} (√2 π / Ω^{1/3}) 2^r` (34), the LCU sum
  (`Finset.range (n_p - 1)`, empty for `n_p = 1`).
* `lamSOS η n_p Ω Z = λ_SOS`, the defining first line of (38), with `λ_{Ṽ_ν} = η + Z_tot` (35),
  `λ_{X̃_{j,ν}} = 1` (36), on the grid `G₀` of `N^{1/3} = 2^{n_p} - 1`. `Z = Z_tot = Σ_ℓ ζ_ℓ`.
* `lamSOSJell η n_p Ω`, the first line of (C1) (`λ_{Ṽ_ν} = η`, no nuclei).
* `lamT η n Ω = λ_T = (3π²/2) η (N^{1/3} - 1)² / Ω^{2/3}` (18).
* `lamEff λ E_gap = √((λ - E_gap) E_gap)`, the closed form of `λ_eff` in (3), `E_gap = E₀ + β`.
-/

namespace SpectralAmpFQ

/-- `N^{1/3} = 2^{n_p} - 1` (Eq. (16) and the remark after (38)). -/
def npGrid (np : ℕ) : ℕ := 2 ^ np - 1

/-- `λ_{T_{j,w}} = Σ_{r=0}^{n_p-2} (√2 π / Ω^{1/3}) 2^r` (Eq. (34), first expression). -/
def lamTjw (np : ℕ) (Ω : ℝ) : ℝ :=
  ∑ r ∈ Finset.range (np - 1), Real.sqrt 2 * Real.pi / cbrtVol Ω * (2 : ℝ) ^ r

/-- `λ_SOS = Σ_j Σ_w λ²_{T_{j,w}} + Σ_{ν ∈ G₀} C_ν λ²_{Ṽ_ν} + Σ_j Σ_{ν ∈ G₀} C_ν λ²_{X̃_{j,ν}}`
(Eq. (38), first line) with `λ_{Ṽ_ν} = η + Z_tot` (35) and `λ_{X̃_{j,ν}} = 1` (36). -/
def lamSOS (η np : ℕ) (Ω Z : ℝ) : ℝ :=
  (∑ _j : Fin η, ∑ _w : Fin 3, lamTjw np Ω ^ 2)
    + (∑ ν ∈ gridG0 (npGrid np), Cnu Ω ν * ((η : ℝ) + Z) ^ 2)
    + (∑ _j : Fin η, ∑ ν ∈ gridG0 (npGrid np), Cnu Ω ν * (1 : ℝ) ^ 2)

/-- Jellium `λ^{(jellium)}_SOS` (Eq. (C1), first line), `λ_{Ṽ_ν} = η`, `λ_{X̃_{j,ν}} = 1`. -/
def lamSOSJell (η np : ℕ) (Ω : ℝ) : ℝ :=
  (∑ _j : Fin η, ∑ _w : Fin 3, lamTjw np Ω ^ 2)
    + (∑ ν ∈ gridG0 (npGrid np), Cnu Ω ν * (η : ℝ) ^ 2)
    + (∑ _j : Fin η, ∑ ν ∈ gridG0 (npGrid np), Cnu Ω ν * (1 : ℝ) ^ 2)

/-- `λ_T = (3π²/2) η (N^{1/3} - 1)² / Ω^{2/3}` (Eq. (18)). -/
def lamT (η n : ℕ) (Ω : ℝ) : ℝ :=
  3 * Real.pi ^ 2 / 2 * ((η : ℝ) * ((n : ℝ) - 1) ^ 2 / Ω ^ ((2 : ℝ) / 3))

/-- `λ_eff = √((λ_SOS - E_gap) E_gap)` (Eq. (3), right-hand side). -/
def lamEff (lamSOS Egap : ℝ) : ℝ := Real.sqrt ((lamSOS - Egap) * Egap)

end SpectralAmpFQ


