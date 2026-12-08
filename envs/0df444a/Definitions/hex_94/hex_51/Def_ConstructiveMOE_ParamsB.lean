-- Prove2me | Definitions.hex_94.hex_51.Def_ConstructiveMOE_ParamsB
-- name    : ConstructiveMOE_ParamsB
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:36:44.405294+00:00
-- url     : https://prove2.me/theorems/94517007-f135-512d-89e8-a27d53c15c6d
-- title:
--   The parameters of Theorem 1.3 ($\gamma=16$, $k=2^{12}$, $L=2J$, $B=2\cdot64^\ell$, $h=8N$, $m(\ell,p_0)$) and its channel $\Psi$
-- statement:
--   For $\ell\ge1$ and $p_0>0$: $\gamma=16$, $k=2^{12}$, $K=2^{17}$, $N=2^{17\ell}$, $L=2J$, $B=2\cdot64^\ell$ (B.41), $h=8N$, $t(\ell,p_0)=\lceil\max\{\frac{\ell+7}{\min(p_0,1/2)},17\ell+7\}\rceil$ (B.43) and
--   $$m(\ell,p_0)=4+\Big\lceil\max\Big\{\frac{\ell+7}{\min(p_0,1/2)},17\ell+7\Big\}\Big\rceil+(17\ell+5)2^{34\ell-1}\qquad(1.5).$$
--   `Psi13`, `W13`, `F13` are the channel (1.6), the unitaries (B.18) and the damping operator (B.21) for these parameters.
--
--   **Formalization Note** The ceiling of the positive real $\max\{\dots\}$ is `Nat.ceil`.
-- source:
--   L. Shou, A. V. Gorshkov, A constructive violation of additivity of minimum output von Neumann entropy, arXiv:2609.23946v2, Appendix B.4, pp. 19–20, (B.40)–(B.45); Theorem 1.3, p. 3, (1.5)

import Mathlib
import Definitions.hex_8f.hex_f7.Def_ConstructiveMOE_ConstructionB

open Matrix

/-!
# The parameters of Theorem 1.3 and its channel `Ψ`

Shou–Gorshkov, arXiv:2609.23946v2, Appendix B.4, pp. 19–20, (B.40)–(B.45); Theorem 1.3, p. 3, (1.5).

For `ℓ ≥ 1` and `p₀ > 0`: `γ = 2⁴ = 16`, `k = 2^12 = 4096`, so `K = 2γk = 2^17` and `N = 2^{17ℓ}`;
`J = ((K + 16γ²)^ℓ − K^ℓ)^{1/2}`, `L = 2J`, `B = 2(4γ)^ℓ = 2 · 64^ℓ` (B.41), `h = 8N` (p. 19),
`t(ℓ, p₀) = ⌈max{(ℓ + 7)/min(p₀, 1/2), 17ℓ + 7}⌉` (B.43) (a positive real, so its ceiling is the
natural number `⌈·⌉₊`), `η = 2^{−t}`, and
`m(ℓ, p₀) = 4 + ⌈max{(ℓ + 7)/min(p₀, 1/2), 17ℓ + 7}⌉ + (17ℓ + 5) 2^{34ℓ−1}` ((1.5), (B.45));
then `M = (16k²)^{4m} = 2^{112m}` and `D = (3 · 2^{336m−2})^{16ℓ}`. `Psi13 ℓ p₀` is the channel `Ψ` of
(1.6) for these parameters, with unitaries `W13` and damping operator `F13`.
-/

namespace ConstructiveMOE

noncomputable section

/-- `γ = 2⁴ = 16` (p. 19). -/
def gammaB : ℕ := 16

/-- `k = 2^12 = 4096` (p. 19). -/
def kB : ℕ := 2 ^ 12

instance kB_neZero : NeZero kB := ⟨by unfold kB; positivity⟩

/-- `N = 2^{17ℓ}` (Theorem 1.3; `= (2γk)^ℓ`). -/
def NB (ℓ : ℕ) : ℕ := 2 ^ (17 * ℓ)

/-- `t(ℓ, p₀) = ⌈max{(ℓ + 7)/min(p₀, 1/2), 17ℓ + 7}⌉` (B.43). -/
def tParam (ℓ : ℕ) (p0 : ℝ) : ℕ :=
  ⌈max (((ℓ : ℝ) + 7) / min p0 (1 / 2)) (17 * (ℓ : ℝ) + 7)⌉₊

/-- `m(ℓ, p₀) = 4 + ⌈max{(ℓ + 7)/min(p₀, 1/2), 17ℓ + 7}⌉ + (17ℓ + 5) 2^{34ℓ−1}` (1.5). -/
def mParam (ℓ : ℕ) (p0 : ℝ) : ℕ :=
  4 + tParam ℓ p0 + (17 * ℓ + 5) * 2 ^ (34 * ℓ - 1)

/-- `L = 2J` (B.41). -/
def LB (ℓ : ℕ) : ℝ := 2 * Jconst kB gammaB ℓ

/-- `B = 2(4γ)^ℓ = 2 · 64^ℓ` (B.41). -/
def BB (ℓ : ℕ) : ℝ := 2 * 64 ^ ℓ

/-- `h = 8N` (p. 19). -/
def hB (ℓ : ℕ) : ℕ := 8 * NB ℓ

/-- The unitaries `W_s` of Theorem 1.3 (B.18). -/
def W13 (ℓ : ℕ) (p0 : ℝ) : Tup kB gammaB ℓ →
    Matrix (GB kB gammaB ℓ (mParam ℓ p0)) (GB kB gammaB ℓ (mParam ℓ p0)) ℂ :=
  Wtup kB gammaB ℓ (mParam ℓ p0)

/-- The hermitian damping operator `F` of Theorem 1.3 (B.21). -/
def F13 (ℓ : ℕ) (p0 : ℝ) :
    Matrix (GB kB gammaB ℓ (mParam ℓ p0)) (GB kB gammaB ℓ (mParam ℓ p0)) ℂ :=
  FB kB gammaB ℓ (mParam ℓ p0) (hB ℓ) (LB ℓ) (BB ℓ)

/-- The channel `Ψ : M_D(C) → M_N(C)` of Theorem 1.3 (1.6). -/
def Psi13 (ℓ : ℕ) (p0 : ℝ) :
    Matrix (GB kB gammaB ℓ (mParam ℓ p0)) (GB kB gammaB ℓ (mParam ℓ p0)) ℂ →
      Matrix (Tup kB gammaB ℓ) (Tup kB gammaB ℓ) ℂ :=
  Psi kB gammaB ℓ (mParam ℓ p0) (hB ℓ) (LB ℓ) (BB ℓ)

end

end ConstructiveMOE


