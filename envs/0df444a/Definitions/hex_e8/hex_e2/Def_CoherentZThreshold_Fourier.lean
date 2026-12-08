-- Prove2me | Definitions.hex_e8.hex_e2.Def_CoherentZThreshold_Fourier
-- name    : CoherentZThreshold_Fourier
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:21:39.6559+00:00
-- url     : https://prove2.me/theorems/e8e2a8a2-939f-5ca4-9808-2734e0cf967b
-- title:
--   Fourier analysis on $\mathbb F_2^N$ and the functions $B_{u,v}$, $a_e$, $f_\alpha$, $g_{\alpha,\beta}$, $g_{\mathrm{ave}|\mu}$, $I^\mu_j$, $C_\mu$, $\Xi_{\alpha|\mu}$
-- statement:
--   For $f,g:\mathbb F_2^N\to\mathbb C$: $\chi_\xi(\mathbf y)=(-1)^{\xi\cdot\mathbf y}$ (34), $\hat f(\xi)=2^{-N}\sum_{\mathbf y}\chi_\xi(\mathbf y)f(\mathbf y)$ (38), $(f*g)(\mathbf x)=2^{-N}\sum_{\mathbf y}f(\mathbf y)g(\mathbf x+\mathbf y)$ (40), $\|f\|_A=\sum_\xi|\hat f(\xi)|$ (42).
--
--   For a CSS code and angles $\theta$: $B_{\mathbf u,\mathbf v}=\sum_{\mathbf s}|A_{\mathbf s,\mathbf u}A_{\mathbf s,\mathbf v}|$ (80); $a_{\mathbf e}=\prod_j(\cos\theta_j)^{1-e_j}(\mathrm i\sin\theta_j)^{e_j}$ (85); $f_\alpha(\mathbf y)=\langle\alpha O_X+\mathbf yH_X|U_\theta|\alpha O_X+\mathbf yH_X\rangle=\prod_j\exp[\mathrm i\theta_j(-1)^{(\alpha O_X)_j+(\mathbf yH_X)_j}]$ (89); $g_{\alpha,\beta}=f_\alpha*f_\beta$ (92); $g_{\mathrm{ave}|\mu}=2^{-k}\sum_{\alpha'}g_{\alpha',\alpha'+\mu}$ (94); $I^\mu_j(\mathbf x)=(1+(-1)^{(\mu O_X)_j+(\mathbf xH_X)_j})/2\in\{0,1\}$ (103); $C_\mu(\mathbf x)=\prod_j[\cos2\theta_j]^{I^\mu_j(\mathbf x)}$ (104); and
--   $$\Xi_{\alpha|\mu}(\mathbf x)=\sum_{\mathbf c:\mathbf cH_X^\top=0}\ \prod_{j:c_j=1}\big[\mathrm i\tan(2\theta_j)(-1)^{(\alpha O_X)_j}I^\mu_j(\mathbf x)\big]\quad(105).$$
--
--   **Formalization Note** No complex conjugation appears in the convolution. $I^\mu_j$ is a natural number in $\{0,1\}$ (used as an exponent). $f_\alpha(\mathbf y)$ is the diagonal entry of $U_\theta$, which is the product (89) by definition of $U_\theta$.
-- source:
--   Tamiya, Koashi, Proof of a positive coherent-error threshold for topological quantum codes, arXiv:2609.20708v1, Sec. II E, Eqs. (34), (38), (40), (42), p. 5; Sec. VI, Eqs. (80), (85), (89), (92), (94), p. 9–10; Sec. VII A, Eqs. (103)–(105), p. 11

import Mathlib
import Definitions.hex_07.hex_1a.Def_CoherentZThreshold_Channel

open Matrix

namespace CoherentZThreshold

/-!
# Fourier analysis on `𝔽₂^N` and the functions `f_α`, `g_{α,β}`, `g_ave|µ`, `I^µ_j`, `C_µ`, `Ξ_{α|µ}`

Tamiya and Koashi, arXiv:2609.20708v1, Sec. II E, Eqs. (34), (38), (40), (42), p. 5;
Sec. VI, Eqs. (80), (85), (89), (92), (94), pp. 9–10; Sec. VII A, Eqs. (103)–(105), p. 11.

Normalizations: `f̂(ξ) = 2^{−N} Σ_y χ_ξ(y) f(y)` and `(f ∗ g)(x) = 2^{−N} Σ_y f(y) g(x + y)` (no
complex conjugation); `‖f‖_A = Σ_ξ |f̂(ξ)|`.
-/

noncomputable section

/-- Eq. (34): the character `χ_ξ(y) = (−1)^{ξ·y}`. -/
def character {N : ℕ} (ξ : F2Vec N) (y : F2Vec N) : ℂ := sgn (ξ ⬝ᵥ y)

/-- Eq. (38): the Fourier transform `f̂(ξ) = 2^{−N} Σ_y χ_ξ(y) f(y)`. -/
def fourier {N : ℕ} (f : F2Vec N → ℂ) (ξ : F2Vec N) : ℂ :=
  ((2 : ℂ) ^ N)⁻¹ * ∑ y : F2Vec N, character ξ y * f y

/-- Eq. (40): the normalized convolution `(f ∗ g)(x) = 2^{−N} Σ_y f(y) g(x + y)`. -/
def conv {N : ℕ} (f g : F2Vec N → ℂ) (x : F2Vec N) : ℂ :=
  ((2 : ℂ) ^ N)⁻¹ * ∑ y : F2Vec N, f y * g (x + y)

/-- Eq. (42): the Fourier 1-norm `‖f‖_A = Σ_ξ |f̂(ξ)|`. -/
def fourierOneNorm {N : ℕ} (f : F2Vec N → ℂ) : ℝ := ∑ ξ : F2Vec N, ‖fourier f ξ‖

variable {n mX mZ k : ℕ}

/-- Eq. (80): the pairwise overlap `B_{u,v} = Σ_s |A_{s,u} A_{s,v}|`. -/
def pairOverlap (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (u v : F2Vec k) : ℝ :=
  ∑ s : F2Vec mX, ‖amp C θ s u * amp C θ s v‖

/-- Eq. (85): the amplitude of the error pattern `Z(e)` in `U_θ = Σ_e a_e Z(e)`,
`a_e = ∏ⱼ (cos θⱼ)^{1−eⱼ} (i sin θⱼ)^{eⱼ}`. -/
def errAmp (θ : Fin n → ℝ) (e : F2Vec n) : ℂ :=
  ∏ j, if e j = 0 then (Real.cos (θ j) : ℂ) else Complex.I * (Real.sin (θ j) : ℂ)

/-- Eq. (89): the phase `f_α(y) = ⟨αO_X + yH_X| U_θ |αO_X + yH_X⟩`
`= ∏ⱼ exp[iθⱼ(−1)^{(αO_X)ⱼ + (yH_X)ⱼ}]`. -/
def fPhase (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (α : F2Vec k) (y : F2Vec mX) : ℂ :=
  Utheta θ (α ᵥ* C.OX + y ᵥ* C.HX) (α ᵥ* C.OX + y ᵥ* C.HX)

/-- Eq. (92): `g_{α,β} = f_α ∗ f_β`. -/
def gConv (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (α β : F2Vec k) : F2Vec mX → ℂ :=
  conv (fPhase C θ α) (fPhase C θ β)

/-- Eq. (94): `g_ave|µ = 2^{−k} Σ_{α'} g_{α', α'+µ}`. -/
def gAve (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (μ : F2Vec k) : F2Vec mX → ℂ :=
  fun x => ((2 : ℂ) ^ k)⁻¹ * ∑ α' : F2Vec k, gConv C θ α' (α' + μ) x

/-- Eq. (103): `I^µ_j(x) = (1 + (−1)^{(µO_X)ⱼ + (xH_X)ⱼ})/2 ∈ {0, 1}`, as a natural number. -/
def Iind (C : CSSCode n mX mZ k) (μ : F2Vec k) (j : Fin n) (x : F2Vec mX) : ℕ :=
  if (μ ᵥ* C.OX + x ᵥ* C.HX) j = 0 then 1 else 0

/-- Eq. (104): `C_µ(x) = ∏ⱼ [cos(2θⱼ)]^{I^µ_j(x)}`. -/
def Cmu (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (μ : F2Vec k) (x : F2Vec mX) : ℝ :=
  ∏ j, Real.cos (2 * θ j) ^ Iind C μ j x

/-- Eq. (105): `Ξ_{α|µ}(x) = Σ_{c : cH_Xᵀ = 0} ∏_{j : cⱼ = 1} [i tan(2θⱼ) (−1)^{(αO_X)ⱼ} I^µ_j(x)]`. -/
def Xi (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (α μ : F2Vec k) (x : F2Vec mX) : ℂ :=
  ∑ c ∈ Finset.univ.filter (fun c : F2Vec n => C.HX *ᵥ c = 0),
    ∏ j ∈ supp c, Complex.I * (Real.tan (2 * θ j) : ℂ) * sgn ((α ᵥ* C.OX) j) *
      (Iind C μ j x : ℂ)

end

end CoherentZThreshold


