-- Prove2me | Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
-- name    : SymBoolFunc_BinomialTransform
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T20:17:57.928735+00:00
-- url     : https://prove2.me/theorems/7c802405-15bc-5a8c-97a7-c5c507ae7700
-- title:
--   Test pairing, generating function $\mathcal S_f$, binomial transform $\mathcal Bf$, Möbius maps, filter polynomials
-- statement:
--   This bundle contains the objects of Section 3.2 and Section 3.4. Here $n\ge0$ and $f\in\mathbb C[X]$ is a *test*.
--
--   - **`testPairing n f a`**: the pairing (3.1) of $f$ with a sequence $a=(a_k)_{k\in\mathbb Z}$ (only $0\le k\le n$ enters),
--   $$\langle f,a\rangle=\sum_{k=0}^n(-1)^k\binom nk f(n-2k)\,a_k .$$
--   - **`testGF n f`**: the generating function (3.6), $\mathcal S_f(z)=\sum_{k=0}^n(-1)^k\binom nk f(n-2k)\,z^k$.
--   - **`binTransform n f`**: the binomial transform (3.4),
--   $$(\mathcal Bf)(x)=\sum_{k=0}^n\binom nk\Bigl(\frac{n-x}{2n}\Bigr)^k\Bigl(\frac{n+x}{2n}\Bigr)^{n-k}f(n-2k).$$
--   - **`xCoord n z`** $=x(z)=n\dfrac{1+z}{1-z}$, the Möbius map of (3.5); $x_\lambda=x(\lambda)$ is the *coordinate* of $\lambda$.
--   - **`lamCoord n x`** $=\lambda(x)=\dfrac{x-n}{x+n}$, the inverse Möbius map of (3.5).
--   - **`filterPoly μ`**: for $\mu_1,\ldots,\mu_K\in\mathbb C$, the polynomial $\prod_{i=1}^K(1-z/\mu_i)$ (the shape of $\mathcal C$ and $\mathcal D$ in Definition 6.2).
--   - **`sharpPoly n μ`**: $\mathcal D^\sharp(x)=\prod_{i=1}^K\dfrac{x-x_{\mu_i}}{n-x_{\mu_i}}$, the polynomial of Lemma 3.3(d).
--
--   Lemma 3.3 relates these objects: $\mathcal S_f(z)=(1-z)^n(\mathcal Bf)(x(z))$, and $\mathcal D(z)=(1-z)^K\mathcal D^\sharp(x(z))$. The whole proof estimates tests through their transforms, and pairings with exponential sequences through these identities.
--
--   **Formalization Note.** Lean's convention $a/0=0$ makes `xCoord n 1` equal to $0$ and `binTransform 0 f` degenerate; the paper uses these only for $z\neq1$ and $n\ge1$.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 3.2, eq. (3.1); Section 3.4, eqs. (3.4)–(3.6) and Lemma 3.3(d); filter polynomials of Definition 6.2. Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/BinomialTransform.lean

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments

namespace SymBoolFunc

open Polynomial Finset

/-- The pairing `⟨f, a⟩ = ∑_{k=0}^n (-1)^k C(n,k) f(n-2k) a_k` (`eq:test-pairing`). -/
noncomputable def testPairing (n : ℕ) (f : ℂ[X]) (a : ℤ → ℂ) : ℂ :=
  ∑ k ∈ range (n + 1), (-1 : ℂ) ^ k * (n.choose k : ℂ) * f.eval ((n : ℂ) - 2 * k) * a k

/-- The generating function `S_f(z) = ∑_k (-1)^k C(n,k) f(n-2k) z^k`
(`eq:test-generating-function`). -/
noncomputable def testGF (n : ℕ) (f : ℂ[X]) : ℂ[X] :=
  ∑ k ∈ range (n + 1), C ((-1 : ℂ) ^ k * (n.choose k : ℂ) * f.eval ((n : ℂ) - 2 * k)) * X ^ k

/-- The binomial transform
`(B f)(x) = ∑_k C(n,k) ((n-x)/(2n))^k ((n+x)/(2n))^{n-k} f(n-2k)`
(`eq:binomial-transform-definition`). -/
noncomputable def binTransform (n : ℕ) (f : ℂ[X]) : ℂ[X] :=
  ∑ k ∈ range (n + 1), C ((n.choose k : ℂ) * f.eval ((n : ℂ) - 2 * k)) *
    (C (1 / (2 * n : ℂ)) * (C (n : ℂ) - X)) ^ k *
    (C (1 / (2 * n : ℂ)) * (C (n : ℂ) + X)) ^ (n - k)

/-- The Möbius map `x(z) = n (1+z)/(1-z)`; `x_λ = x(λ)` is the coordinate of `λ`
(`eq:moebius-maps`). -/
noncomputable def xCoord (n : ℕ) (z : ℂ) : ℂ := n * (1 + z) / (1 - z)

/-- The inverse Möbius map `λ(x) = (x-n)/(x+n)` (`eq:moebius-maps`). -/
noncomputable def lamCoord (n : ℕ) (x : ℂ) : ℂ := (x - n) / (x + n)

/-- The filter polynomial `∏_i (1 - z/μ_i)`. -/
noncomputable def filterPoly {K : ℕ} (μ : Fin K → ℂ) : ℂ[X] :=
  ∏ i, (1 - C (μ i)⁻¹ * X)

/-- The polynomial `D♯(x) = ∏_i (x - x_{μ_i})/(n - x_{μ_i})` of Lemma
`lem:binomial-transform`(d). -/
noncomputable def sharpPoly (n : ℕ) {K : ℕ} (μ : Fin K → ℂ) : ℂ[X] :=
  ∏ i, C ((n : ℂ) - xCoord n (μ i))⁻¹ * (X - C (xCoord n (μ i)))

end SymBoolFunc


