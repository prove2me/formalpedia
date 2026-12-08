-- Prove2me | Definitions.hex_c7.hex_a1.Def_ParSparseBlossom_Parameters
-- name    : ParSparseBlossom_Parameters
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:19:19.175345+00:00
-- url     : https://prove2.me/theorems/c7a1b7b5-75f2-575e-8496-90a87bc5b39b
-- title:
--   Stopping sequences $\varphi_k$, the threshold $p_{th}$ of (S110), the asymptotic parameters (S190)-(S191) and the finite-size schedule
-- statement:
--   Parameter objects of the clustering analysis, all indexed by the level $k\ge1$.
--
--   - $\varphi_1=1$, $\varphi_k=1-\sum_{k''=1}^{k-1}\frac{(\varphi_{k''}+2)(d^E_{k''}+w_{\max})}{(\varphi_{k''}+1)(d^E_{k''}+w_{\max})+\varphi_{k''}(b^E_{k''}-w_{\max})}$ (S123) (`phiE`) and its vertex version $\varphi_k=1-\sum\frac{(\varphi_{k''}+2)d^V_{k''}}{(\varphi_{k''}+1)d^V_{k''}+\varphi_{k''}b^V_{k''}}$ (S147) (`phiV`).
--   - Conditions: (S124) $\varphi_k>2\frac{d^E_k+w_{\max}}{b^E_k-w_{\max}}>0$ (`CondS22`, as printed on p. 28); (S148) $\varphi_k>2d^V_k/b^V_k>0$ (`CondS26`).
--   - The error-clustering threshold (S110): $p_{th}=1/\big(\xi A\lambda^{c\Delta}(\lambda^{-f(1)}+\Lambda(\beta+(\gamma+w_{\max}\lambda^{-f(1)})/2))^\Delta\big)$.
--   - The asymptotic parameters (S190) $b^E_k=\beta\lambda^{(k+1)\log(k+1)}+w_{\max}$, $d^E_k=\gamma\lambda^{k\log k}-w_{\max}$ and (S191) $b^V_k=\beta\lambda^{(k+1)\log(k+1)}$, $d^V_k=\gamma\lambda^{k\log k}$, $f(k)=k\log k$, $c=\sum_{n\ge2}n\log n/2^{n-1}$ (S195), and the real zeta function $\zeta(s)=\sum_{n\ge1}n^{-s}$.
--   - The finite-size schedule (S285)-(S292): target $\bar\varphi_k=\varphi_{\min}+(1-\varphi_{\min})q^{k-1}$; $d^V_1=w_{\max}+1$, $\varphi_1=1$; $\Phi_{k+1}(b)=\varphi_k-\frac{(\varphi_k+2)d^V_k}{(\varphi_k+1)d^V_k+\varphi_kb}$; $b^V_k$ the smallest positive integer with $b^V_k\ge d^V_k$, $\varphi_k>2d^V_k/b^V_k$, $\Phi_{k+1}(b^V_k)\ge\bar\varphi_{k+1}$; $\varphi_{k+1}=\Phi_{k+1}(b^V_k)$, $d^V_{k+1}=3d^V_k+4b^V_k+2w_{\max}$.
--
--   **Formalization Note** Logarithms are natural; $\lambda^x$ is the real power. If no admissible $b^V_k$ exists the schedule records $0$ (Proposition S36 states that this never happens). Values at index $0$ are never used.
-- source:
--   Mikami, Yamasaki, Sparse-Blossom Decoding in o(1) Time, arXiv:2609.12262v1, Lemmas S22 and S26, (S123), (S124), (S147), (S148), pp. 28, 31-32; Lemma S16, (S110), p. 26; Sec. S8, (S190)-(S196), pp. 37-38; Algorithm 3 and Sec. S11, (S285)-(S292), pp. 13, 44

import Mathlib

/-!
Clustering parameters of *Sparse-Blossom Decoding in `o(1)` Time* (Mikami, Yamasaki,
arXiv:2609.12262v1): the stopping-guarantee sequences `φ_k` of Lemmas S22 and S26 ((S123),
(S147), pp. 28, 31) and their conditions (S124), (S148); the error-clustering threshold (S110)
of Lemma S16 (p. 26); the asymptotic parameter choice of Sec. S8 ((S190)-(S192), p. 37); the
finite-size parameter schedule of Algorithm 3 and Sec. S11 ((S285)-(S292), pp. 13, 44).

All sequences are indexed by the level `k ≥ 1`; values at index `0` are never used.
Logarithms are natural (p. 4); `λ^x` is the real power `Real.rpow`.
-/

set_option autoImplicit false

namespace ParSparseBlossom

/-- Partial sums `S_k = Σ_{k''=1}^{k-1} g(k'', φ_{k''})` of a recursion of the form (S123):
`S_1 = 0`, `S_{k+1} = S_k + g(k, 1 - S_k)` (index `0` equals index `1`). -/
noncomputable def phiPartial (g : ℕ → ℝ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | k + 2 => phiPartial g (k + 1) + g (k + 1) (1 - phiPartial g (k + 1))

/-- The sequence `φ_1 = 1`, `φ_k = 1 - Σ_{k''=1}^{k-1} g(k'', φ_{k''})` (`k ≥ 2`). -/
noncomputable def phiSeq (g : ℕ → ℝ → ℝ) (k : ℕ) : ℝ := 1 - phiPartial g k

/-- The summand of (S123): `(φ + 2)(d_k + w_max) / ((φ + 1)(d_k + w_max) + φ(b_k - w_max))`. -/
noncomputable def gE (wmax : ℝ) (d b : ℕ → ℝ) (k : ℕ) (φ : ℝ) : ℝ :=
  (φ + 2) * (d k + wmax) / ((φ + 1) * (d k + wmax) + φ * (b k - wmax))

/-- The summand of (S147): `(φ + 2) d_k / ((φ + 1) d_k + φ b_k)`. -/
noncomputable def gV (d b : ℕ → ℝ) (k : ℕ) (φ : ℝ) : ℝ :=
  (φ + 2) * d k / ((φ + 1) * d k + φ * b k)

/-- `φ_k` of Lemma S22, (S123), for edge parameters `d^E, b^E`. -/
noncomputable def phiE (wmax : ℝ) (d b : ℕ → ℝ) : ℕ → ℝ := phiSeq (gE wmax d b)

/-- `φ_k` of Lemma S26, (S147), for vertex parameters `d^V, b^V`. -/
noncomputable def phiV (d b : ℕ → ℝ) : ℕ → ℝ := phiSeq (gV d b)

/-- Condition (S124) of Lemma S22: `φ_k > 2(d^E_k + w_max)/(b^E_k - w_max) > 0` for all `k ≥ 1`
(as printed on p. 28; the same inequality is (S139) in the proof and (S211) in Sec. S8). -/
def CondS22 (wmax : ℝ) (d b : ℕ → ℝ) : Prop :=
  ∀ k, 1 ≤ k → 0 < 2 * (d k + wmax) / (b k - wmax) ∧
    2 * (d k + wmax) / (b k - wmax) < phiE wmax d b k

/-- Condition (S148) of Lemma S26: `φ_k > 2d^V_k/b^V_k > 0` for all `k ≥ 1`. -/
def CondS26 (d b : ℕ → ℝ) : Prop :=
  ∀ k, 1 ≤ k → 0 < 2 * d k / b k ∧ 2 * d k / b k < phiV d b k

/-- The error-clustering threshold (S110)/(14):
`p_th = 1 / (ξ A λ^{cΔ} (λ^{-f(1)} + Λ(β + (γ + w_max λ^{-f(1)})/2))^Δ)`. -/
noncomputable def pthS110 (ξ A lam c Δ Λ β γ wmax f1 : ℝ) : ℝ :=
  1 / (ξ * A * lam ^ (c * Δ) *
    (lam ^ (-f1) + Λ * (β + (γ + wmax * lam ^ (-f1)) / 2)) ^ Δ)

/-- `f(k) = k log k` (S192). -/
noncomputable def fKlogK (k : ℕ) : ℝ := (k : ℝ) * Real.log k

/-- (S190): `b^E_k = β λ^{(k+1) log(k+1)} + w_max`. -/
noncomputable def bEasym (β lam wmax : ℝ) (k : ℕ) : ℝ := β * lam ^ fKlogK (k + 1) + wmax

/-- (S190): `d^E_k = γ λ^{k log k} - w_max`. -/
noncomputable def dEasym (γ lam wmax : ℝ) (k : ℕ) : ℝ := γ * lam ^ fKlogK k - wmax

/-- (S191): `b^V_k = β λ^{(k+1) log(k+1)}`. -/
noncomputable def bVasym (β lam : ℝ) (k : ℕ) : ℝ := β * lam ^ fKlogK (k + 1)

/-- (S191): `d^V_k = γ λ^{k log k}`. -/
noncomputable def dVasym (γ lam : ℝ) (k : ℕ) : ℝ := γ * lam ^ fKlogK k

/-- The Riemann zeta function on the reals, `ζ(s) = Σ_{n ≥ 1} n^{-s}` (a convergent series for
`s > 1`, the only arguments used: (S196) at `s = log λ`, `λ > e`). -/
noncomputable def zetaR (s : ℝ) : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ s

/-- The constant `c = Σ_{n ≥ 2} n log n / 2^{n-1}` of (S195). -/
noncomputable def cKlogK : ℝ := ∑' n : ℕ, fKlogK (n + 2) / 2 ^ (n + 1)

/-! ### The finite-size parameter schedule (Algorithm 3, (S285)-(S292)) -/

/-- (S285)/(25): the target sequence `φ̄_k = φ_min + (1 - φ_min) q^{k-1}`. -/
noncomputable def phiTarget (φmin q : ℝ) (k : ℕ) : ℝ := φmin + (1 - φmin) * q ^ (k - 1)

/-- (S287)/(26): `Φ_{k+1}(b) = φ_k - (φ_k + 2) d^V_k / ((φ_k + 1) d^V_k + φ_k b)`. -/
noncomputable def PhiNext (dk φk b : ℝ) : ℝ := φk - (φk + 2) * dk / ((φk + 1) * dk + φk * b)

/-- (S288)-(S290): `b` is an admissible buffer at level `k` for current values `d^V_k`, `φ_k`:
`b ≥ d^V_k`, `φ_k > 2 d^V_k / b` and `Φ_{k+1}(b) ≥ φ̄_{k+1}`. -/
def SchedAdmissible (φmin q : ℝ) (k : ℕ) (dk φk : ℝ) (b : ℕ) : Prop :=
  dk ≤ b ∧ 2 * dk / b < φk ∧ phiTarget φmin q (k + 1) ≤ PhiNext dk φk b

open Classical in
/-- The smallest positive integer admissible buffer (`0` if none exists). -/
noncomputable def schedB (φmin q : ℝ) (k : ℕ) (dk φk : ℝ) : ℕ :=
  if h : ∃ b : ℕ, 0 < b ∧ SchedAdmissible φmin q k dk φk b then Nat.find h else 0

/-- The pair `(d^V_k, φ_k)` of the schedule: `d^V_1 = w_max + 1`, `φ_1 = 1` (S286), and
`φ_{k+1} = Φ_{k+1}(b^V_k)`, `d^V_{k+1} = 3 d^V_k + 4 b^V_k + 2 w_max` ((S291), (S292)).
Index `0` equals index `1`. -/
noncomputable def schedState (φmin q wmax : ℝ) : ℕ → ℝ × ℝ
  | 0 => (wmax + 1, 1)
  | 1 => (wmax + 1, 1)
  | k + 2 =>
    let s := schedState φmin q wmax (k + 1)
    let b : ℝ := schedB φmin q (k + 1) s.1 s.2
    (3 * s.1 + 4 * b + 2 * wmax, PhiNext s.1 s.2 b)

/-- The scheduled diameter parameter `d^V_k`. -/
noncomputable def schedD (φmin q wmax : ℝ) (k : ℕ) : ℝ := (schedState φmin q wmax k).1

/-- The scheduled `φ_k` (actual, unbarred, (S291)). -/
noncomputable def schedPhi (φmin q wmax : ℝ) (k : ℕ) : ℝ := (schedState φmin q wmax k).2

/-- The scheduled buffer parameter `b^V_k`: the smallest admissible positive integer. -/
noncomputable def schedBV (φmin q wmax : ℝ) (k : ℕ) : ℝ :=
  (schedB φmin q k (schedD φmin q wmax k) (schedPhi φmin q wmax k) : ℝ)

end ParSparseBlossom


