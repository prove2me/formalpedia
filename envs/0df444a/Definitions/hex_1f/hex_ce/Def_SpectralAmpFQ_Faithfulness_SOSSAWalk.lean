-- Prove2me | Definitions.hex_1f.hex_ce.Def_SpectralAmpFQ_Faithfulness_SOSSAWalk
-- name    : SpectralAmpFQ_Faithfulness_SOSSAWalk
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-14T22:18:16.371952+00:00
-- url     : https://prove2.me/theorems/1fce47ad-9aae-5699-99b4-ab929aea56a6
-- title:
--   The SOSSA terms $O_\alpha$ of Eq. (26), their normalizations $\lambda_\alpha$ (Eqs. (34)-(36)) and the LCU unitaries of Eq. (63)
-- statement:
--   Fix $\eta$ electrons, the grid $G$ of $N^{1/3}=n$ and the published operators $T_{j,w}$, $\tilde V_\nu$, $\tilde X_{j,\nu}$, $C_\nu$.
--
--   - **Index of the SOS terms.** $\alpha$ is one of $(j,w)\in\{1..\eta\}\times\{x,y,z\}$, $\nu\in G_0$, or $(j,\nu)\in\{1..\eta\}\times G_0$.
--   - **Output space.** For $T_{j,w}$ and $V_\nu$ it is the register space $\mathbb C^{G^\eta}$. For $X_{j,\nu}$ it is the space with momenta in the box $B\supseteq G-G_0$ (the codomain of the published rectangular $\tilde X_{j,\nu}$).
--   - **Generators.** $O_{(j,w)}=T_{j,w}$ (27), $O_\nu=V_\nu=\sqrt{C_\nu}\,\tilde V_\nu$ (28), (65), and $O_{(j,\nu)}=X_{j,\nu}=\sqrt{C_\nu}\,\tilde X_{j,\nu}$ (29), (68).
--   - **Normalizations** on the grid $N^{1/3}=2^{n_p}-1$: $\lambda_{(j,w)}=\lambda_{T_{j,w}}=\sum_{r=0}^{n_p-2}(\sqrt2\pi/\Omega^{1/3})2^r$ (34), $\lambda_\nu=\sqrt{C_\nu}\,(\eta+Z_{\mathrm{tot}})$ (35), and $\lambda_{(j,\nu)}=\sqrt{C_\nu}$ (36).
--   - **Magnitude bits.** $p_{w,r}\in\{0,1\}$ is the $r$-th binary digit of $|p_w|$ (sign-magnitude representation).
--   - **LCU unitaries of (63).** $D_{j,w,b,r}=\sum_{p\in G}(-1)^{b(1+p_{w,r})}|p\rangle\langle p|_j$ for $b\in\{0,1\}$. Their coefficients are $c_r=\tfrac12(\sqrt2\pi/\Omega^{1/3})2^r$.
--
--   **Formalization Note** $\lambda_{\tilde V_\nu}=\eta+Z_{\mathrm{tot}}$ and $\lambda_{\tilde X_{j,\nu}}=1$ in (35)-(36) are the normalizations of $\tilde V_\nu$ and $\tilde X_{j,\nu}$. The SOS terms are $C_\nu\tilde V_\nu^\dagger\tilde V_\nu=V_\nu^\dagger V_\nu$. This item uses the generators $V_\nu=\sqrt{C_\nu}\tilde V_\nu$, $X_{j,\nu}=\sqrt{C_\nu}\tilde X_{j,\nu}$ of (65), (68) with normalizations $\sqrt{C_\nu}\lambda_{\tilde V_\nu}$ and $\sqrt{C_\nu}\lambda_{\tilde X_{j,\nu}}$. Their squares are the weighted terms of (38).
-- source:
--   arXiv:2607.15358v1, Eqs. (26)-(30), (34)-(36), pp. 5-6; Eqs. (63)-(68), p. 10

import Mathlib
import Definitions.hex_78.hex_84.Def_SpectralAmpFQ_Norms

set_option autoImplicit false

open scoped Matrix

noncomputable section

/-!
# The SOSSA terms of Eq. (26) as an indexed family, their normalizations, and the LCU of Eq. (63)

arXiv:2607.15358v1, Eqs. (26)-(30), (34)-(36), p. 5-6; Eqs. (63)-(68), p. 10.

* `SIdx η n = (Fin η × Fin 3) ⊕ G₀ ⊕ (Fin η × G₀)`: the index `α` of the SOS terms
  `T_{j,w}`, `V_ν = √C_ν Ṽ_ν` and `X_{j,ν} = √C_ν X̃_{j,ν}` (Eqs. (26), (65), (68)).
* `SOut η n α`: the output space of term `α`: the register space `Reg η n` for `T_{j,w}` and
  `V_ν`, and `Fin η → B` (the box `B ⊇ G - G₀` of the published `Xtilde`) for `X_{j,ν}`
  (rectangular).
* `sGen η n Ω ζ R α = O_α ∈ {T_{j,w}, √C_ν Ṽ_ν, √C_ν X̃_{j,ν}}` (published `Tjw`, `Vtilde`,
  `Xtilde`).
* `sLam η np Ω Z α = λ_α`: `λ_{T_{j,w}}` (Eq. (34), published `lamTjw`), `√C_ν (η + Z_tot)`
  (Eqs. (35), (65)) and `√C_ν` (Eqs. (36), (68)).
* `magBit p w r = p_{w,r} ∈ {0, 1}`: the `r`-th bit of `|p_w|` (sign-magnitude representation).
* `lcuSign η n j w b r = Σ_{p ∈ G} (-1)^{b (1 + p_{w,r})} |p⟩⟨p|_j` (the unitaries of Eq. (63)).
* `lcuCoeff Ω r = ½ (√2 π / Ω^{1/3}) 2^r` (the LCU coefficients of Eq. (63)).
-/

namespace SpectralAmpFQ.Faithfulness

open SpectralAmpFQ

/-- Index of the SOS terms: `(j, w)` for `T_{j,w}`, `ν ∈ G₀` for `V_ν`, `(j, ν)` for `X_{j,ν}`. -/
abbrev SIdx (η n : ℕ) := (Fin η × Fin 3) ⊕ ↥(gridG0 n) ⊕ (Fin η × ↥(gridG0 n))

/-- Output space of the SOS term `α` (rectangular for `X_{j,ν}`). -/
def SOut (η n : ℕ) : SIdx η n → Type
  | Sum.inl _ => Reg η n
  | Sum.inr (Sum.inl _) => Reg η n
  | Sum.inr (Sum.inr _) => Fin η → ↥(gridB n)

instance instFintypeSOut (η n : ℕ) : ∀ α : SIdx η n, Fintype (SOut η n α)
  | Sum.inl _ => inferInstanceAs (Fintype (Reg η n))
  | Sum.inr (Sum.inl _) => inferInstanceAs (Fintype (Reg η n))
  | Sum.inr (Sum.inr _) => inferInstanceAs (Fintype (Fin η → ↥(gridB n)))

instance instDecidableEqSOut (η n : ℕ) : ∀ α : SIdx η n, DecidableEq (SOut η n α)
  | Sum.inl _ => inferInstanceAs (DecidableEq (Reg η n))
  | Sum.inr (Sum.inl _) => inferInstanceAs (DecidableEq (Reg η n))
  | Sum.inr (Sum.inr _) => inferInstanceAs (DecidableEq (Fin η → ↥(gridB n)))

/-- The SOS generators `O_α`: `T_{j,w}` (27), `V_ν = √C_ν Ṽ_ν` (28), (65), and
`X_{j,ν} = √C_ν X̃_{j,ν}` (29), (68). -/
def sGen {ι : Type*} [Fintype ι] (η n : ℕ) (Ω : ℝ) (ζ : ι → ℝ) (R : ι → Fin 3 → ℝ) :
    (α : SIdx η n) → Matrix (SOut η n α) (Reg η n) ℂ
  | Sum.inl jw => Tjw η n Ω jw.1 jw.2
  | Sum.inr (Sum.inl ν) => ((Real.sqrt (Cnu Ω ν) : ℝ) : ℂ) • Vtilde η n Ω ζ R ν
  | Sum.inr (Sum.inr jν) => ((Real.sqrt (Cnu Ω jν.2) : ℝ) : ℂ) • Xtilde η n jν.1 jν.2

/-- The block-encoding normalizations `λ_α` of the generators on the grid `N^{1/3} = 2^{n_p} - 1`:
`λ_{T_{j,w}}` (34), `√C_ν λ_{Ṽ_ν} = √C_ν (η + Z_tot)` (35), `√C_ν λ_{X̃_{j,ν}} = √C_ν` (36). -/
def sLam (η np : ℕ) (Ω Z : ℝ) : SIdx η (npGrid np) → ℝ
  | Sum.inl _ => lamTjw np Ω
  | Sum.inr (Sum.inl ν) => Real.sqrt (Cnu Ω ν) * ((η : ℝ) + Z)
  | Sum.inr (Sum.inr jν) => Real.sqrt (Cnu Ω jν.2)

/-- `p_{w,r}`: the `r`-th binary digit of `|p_w|` (sign-magnitude representation), as `0` or `1`. -/
def magBit (p : Mom) (w : Fin 3) (r : ℕ) : ℕ :=
  if Nat.testBit (p w).natAbs r then 1 else 0

/-- The diagonal unitary `Σ_{p ∈ G} (-1)^{b (1 + p_{w,r})} |p⟩⟨p|_j` of Eq. (63), `b ∈ {0, 1}`. -/
def lcuSign (η n : ℕ) (j : Fin η) (w : Fin 3) (b : Fin 2) (r : ℕ) :
    Matrix (Reg η n) (Reg η n) ℂ :=
  liftAt j (Matrix.diagonal fun p : ↥(gridG n) =>
    (-1 : ℂ) ^ ((b : ℕ) * (1 + magBit (p : Mom) w r)))

/-- The coefficient `½ (√2 π / Ω^{1/3}) 2^r` of Eq. (63). -/
def lcuCoeff (Ω : ℝ) (r : ℕ) : ℝ :=
  1 / 2 * (Real.sqrt 2 * Real.pi / cbrtVol Ω * (2 : ℝ) ^ r)

end SpectralAmpFQ.Faithfulness


