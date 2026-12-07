-- Prove2me | Definitions.hex_e5.hex_85.Def_AdessoEoF_Scalars
-- name    : AdessoEoF_Scalars
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:10:43.056649+00:00
-- url     : https://prove2.me/theorems/e585e3f6-6668-53bd-9b2e-89f825ada965
-- title:
--   TMSV functions $g$, $\mathcal E(q)$, $d_t(q)$, $\lambda_{q,t}$ and Schmidt-sequence functionals
-- statement:
--   All logarithms are natural (nats). Let $g(y)=(y+1)\ln(y+1)-y\ln y$ (with $0\ln 0=0$, so $g(0)=0$). For the two-mode squeezed vacuum $|\Psi_q\rangle$, $0\le q<1$, the entanglement and the generalized EPR expectation are
--
--   $$
--   \mathcal E(q)=g\Big(\frac{q^2}{1-q^2}\Big),\qquad d_t(q)=\frac{(1-tq)^2}{1-q^2}.
--   $$
--
--   For $0<q<t\le 1$ the multiplier of Theorem 1 is $\lambda_{q,t}=-2q\ln q/[(t-q)(1-tq)]$. The balanced bound of Eq. (10) is $g\big((1-\delta)^2/(4\delta)\big)$ for $0<\delta<1$ and $0$ otherwise.
--
--   For real sequences: the Shannon entropy $H(p)=-\sum_n p_n\ln p_n$, the Dirichlet sum $F_t(z)=\sum_n(n+1)(tz_n-z_{n+1})^2$ and the defect sum $\sum_n(n+1)\big((tc_n-c_{n+1})_+\big)^2$.
--
--   These scalar functions appear in every bound of the mission.
--
--   **Formalization Note** The three series are sums of nonnegative terms taken in $[0,\infty]$, so a divergent series has the value $\infty$.
-- source:
--   G. Adesso, Optimality of Gaussian Entanglement of Formation, arXiv:2608.01909v3, Eqs. (5)-(8), (10), (S2), (S8), (S37), (S47), pp. 2, 7-9

import Mathlib

open scoped ENNReal

namespace AdessoEoF

/-!
# Scalar functions of the TMSV family and of Schmidt sequences

G. Adesso, *Optimality of Gaussian Entanglement of Formation*, arXiv:2608.01909v3,
Eqs. (5)–(7), (8), (10), (S2), (S8), (S37), (S47).

All logarithms are natural (entropies in nats).

* `gFun y = (y + 1) ln (y + 1) − y ln y` (with `0 ln 0 = 0`, so `g 0 = 0`), Eq. (6).
* `calE q = g (q² / (1 − q²))`, the entanglement `ℰ(q)` of the two-mode squeezed vacuum `Ψ_q`,
  Eq. (6).
* `dt t q = (1 − t q)² / (1 − q²)`, the generalized EPR expectation `d_t(q) = ⟨Ψ_q|D̂_t|Ψ_q⟩`,
  Eq. (7).
* `lam q t = −2 q ln q / ((t − q)(1 − t q))`, the multiplier `λ_{q,t}` of Theorem 1, Eq. (8)
  and (S47); it is used only for `0 < q < t ≤ 1`.
* `balancedBound δ = g((1 − δ)² / (4 δ))` for `0 < δ < 1` and `0` otherwise, the right-hand side
  of Eq. (10) "set to zero for `δ ≥ 1`".
* For a real sequence `c`, `seqEntropy p = −∑ p_n ln p_n` (Shannon entropy in nats of a
  nonnegative sequence, Eq. (S2)), `dirichletF t z = ∑ (n + 1)(t z_n − z_{n+1})²` (Eq. (S37)) and
  `defectSum t c = ∑ (n + 1) ((t c_n − c_{n+1})_+)²` (Eq. (S8)).

**Formalization Note.** The three series are sums of nonnegative terms and are taken in `ℝ≥0∞`,
so a divergent series has the value `∞` (never a junk `0`). `Real.negMulLog x = −x ln x`.
-/

/-- `g(y) = (y+1) ln(y+1) − y ln y`, with `0 ln 0 = 0` (Eq. (6)). -/
noncomputable def gFun (y : ℝ) : ℝ :=
  Real.negMulLog y - Real.negMulLog (y + 1)

/-- `ℰ(q) = g(q²/(1 − q²))`, the entanglement entropy of the TMSV `Ψ_q`, `0 ≤ q < 1` (Eq. (6)). -/
noncomputable def calE (q : ℝ) : ℝ := gFun (q ^ 2 / (1 - q ^ 2))

/-- `d_t(q) = (1 − tq)²/(1 − q²)`, the generalized EPR expectation of `Ψ_q` (Eq. (7)). -/
noncomputable def dt (t q : ℝ) : ℝ := (1 - t * q) ^ 2 / (1 - q ^ 2)

/-- `λ_{q,t} = −2 q ln q / ((t − q)(1 − t q))` (Eq. (8), (S47)); used for `0 < q < t ≤ 1`. -/
noncomputable def lam (q t : ℝ) : ℝ := -2 * q * Real.log q / ((t - q) * (1 - t * q))

/-- The balanced bound of Eq. (10): `g((1 − δ)²/(4δ))` for `0 < δ < 1`, and `0` otherwise. -/
noncomputable def balancedBound (δ : ℝ) : ℝ :=
  if 0 < δ ∧ δ < 1 then gFun ((1 - δ) ^ 2 / (4 * δ)) else 0

/-- Shannon entropy in nats `H(p) = −∑ₙ pₙ ln pₙ` of a nonnegative sequence (Eq. (S2)),
in `ℝ≥0∞`. Applied to `p = c²` for a normalized sequence `c`. -/
noncomputable def seqEntropy (p : ℕ → ℝ) : ℝ≥0∞ :=
  ∑' n, ENNReal.ofReal (Real.negMulLog (p n))

/-- `F_t(z) = ∑ₙ (n+1)(t zₙ − z_{n+1})²` (Eq. (S37)), in `ℝ≥0∞`. -/
noncomputable def dirichletF (t : ℝ) (z : ℕ → ℝ) : ℝ≥0∞ :=
  ∑' n : ℕ, ENNReal.ofReal (((n : ℝ) + 1) * (t * z n - z (n + 1)) ^ 2)

/-- The defect sum `∑ₙ (n+1) ((t cₙ − c_{n+1})_+)²` of Eq. (S8), in `ℝ≥0∞`. -/
noncomputable def defectSum (t : ℝ) (c : ℕ → ℝ) : ℝ≥0∞ :=
  ∑' n : ℕ, ENNReal.ofReal (((n : ℝ) + 1) * (max (t * c n - c (n + 1)) 0) ^ 2)

end AdessoEoF


