-- Prove2me | Definitions.hex_fe.hex_c5.Def_QMAQCMASpecForr_Poly
-- name    : QMAQCMASpecForr_Poly
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:46:56.654427+00:00
-- url     : https://prove2.me/theorems/fec55c7d-2a59-5b15-89fe-14346b133056
-- title:
--   Predicates (125a)-(125b), $\mathrm{Taylor}_d$, Chebyshev truncations, $\mathrm{Flat}_{\varepsilon,M,r}$, $\mathrm{TSqrt}$, $p_0,p_1$ and $\mathrm{AKraus}_{\varepsilon,\mathbf x}$
-- statement:
--   - (125a)-(125b): for all integers $m>0$, $\|\mathrm{Con}_mW\mathrm{Con}_m\|_{op}\le Mm$ and $W\mathrm{Con}_m=\mathrm{Con}_{m+2}W\mathrm{Con}_m=\mathrm{Con}_{m+2}W\mathrm{Con}_{m+2}\mathrm{Con}_m$.
--   - $\mathrm{Taylor}_d(z)=\sum_{j\le d}z^j/j!$; $\mathrm{Cheby}_k$ (Mathlib's Chebyshev $T_k$); $a^{(s)}_k$ the coefficients of $z^s=\sum_ka^{(s)}_k\mathrm{Cheby}_k(z)$; $\mathrm{TCheby}_{s,d}=\sum_{k\le d}a^{(s)}_k\mathrm{Cheby}_k$.
--   - $\mathrm{Flat}_{\varepsilon,M,r}(z)=\sum_{k=0}^{d'}b_k\,\mathrm{Taylor}_d(-\tfrac kwz)$, $b_k$ the monomial coefficients of $\mathrm{TCheby}_{w,d'}$, $w=\lceil36M^2\ln(2/\varepsilon)\rceil$, $d'=\lceil\sqrt{72M^2\ln^2(2/\varepsilon)}\rceil$, $d=\lceil4((9M+1)\ln(1/\varepsilon)+\ln2)+r\rceil$ (147).
--   - $\binom{1/2}{k}$ (10); $\mathrm{TSqrt}(z)=\sum_{k\le d''}\binom{1/2}{k}(-\tfrac12)^kz^k$ with $d''=\lceil4+\tfrac32(\ln T+\ln(1/\varepsilon))\rceil$ (152); $p_0(z)=1-z^2$, $p_1(z)=\sqrt2z\,\mathrm{TSqrt}(z^2)$ (153).
--   - $\mathrm{AKraus}_{\varepsilon,\mathbf x}(z)=\sum_{k_1,\dots,k_T=0}^{3d''}\big(\prod_ic^{(x_i)}_{k_i}\big)\mathrm{Flat}_{\varepsilon/(2\cdot2^T),JM,r}\big(\kappa\sum_ik_iz_i/2\big)$, $J=\sum_ik_i$ (164), (170a).
--
--   **Formalization Note** Readings of the proof's parameters: $w$, $d$ and $d''$ are rounded up to integers ($z^w$ needs an integer $w$; the sum (152) needs an integer limit); (147) sums $k=0,\dots,d'$ (all coefficients of $\mathrm{TCheby}_{w,d'}$); (164) prints $\mathrm{Flat}(-\kappa\sum_ik_iz_i/2)$, but (166) and the use of Flat as an approximation of $\exp(-W)$ require $\mathrm{Flat}(\kappa\sum_ik_iz_i/2)$; the explicit formula for $a^{(s)}_k$ is the unique Chebyshev expansion of $z^s$.
-- source:
--   arXiv:2511.09551v2, eqs. (124)-(125), p. 62; (132)-(134), p. 63; (147), p. 65; (10), p. 22; (152)-(153), p. 66; (163)-(164), p. 68

import Mathlib
import Definitions.hex_ba.hex_53.Def_QMAQCMASpecForr_Purify

set_option autoImplicit false

/-!
The polynomial approximations of Section 12 of Bostanci, Haferkamp, Nirkhe, Zhandry, *Separating
QMA from QCMA with a classical oracle* (arXiv:2511.09551v2, pp. 62–68): the predicates (125a)–(125b)
of Lemma 12.7, `Taylor_d` (124), the Chebyshev coefficients `a^{(s)}_k` and `TCheby_{s,d}`
(132)–(134), `Flat_{ε,M,r}` (147), the generalized binomial coefficient (10), `TSqrt` (152),
`p₀`, `p₁` (153) and `AKraus_{ε,𝐱}` (164).
-/

namespace QMAQCMASpecForr

open scoped BigOperators
open Matrix Classical Polynomial

/-- The predicates (125a)–(125b) of Lemma 12.7 (p. 62) on an operator `W` on `ℓ` bosons with
constant `M`: for all integers `m > 0`, `‖Con_m · W · Con_m‖_op ≤ M m` and
`W · Con_m = Con_{m+2} · W · Con_m = Con_{m+2} · W · Con_{m+2} · Con_m`. -/
def Pred127 {n ℓ : ℕ} (M : ℝ) (W : Matrix (Fock n ℓ) (Fock n ℓ) ℂ) : Prop :=
  ∀ m : ℕ, 0 < m →
    opNorm (Con (m : ℝ) * W * Con (m : ℝ)) ≤ M * m ∧
    W * Con (m : ℝ) = Con ((m : ℝ) + 2) * W * Con (m : ℝ) ∧
    Con ((m : ℝ) + 2) * W * Con (m : ℝ) =
      Con ((m : ℝ) + 2) * W * Con ((m : ℝ) + 2) * Con (m : ℝ)

/-- `Taylor_d(z) = ∑_{j=0}^{d} z^j / j!` (eq. (124)). -/
noncomputable def taylorPoly (d : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (d + 1), C (1 / (j.factorial : ℝ)) * X ^ j

/-- The Chebyshev coefficients `a^{(s)}_k` of `z^s = ∑_k a^{(s)}_k Cheby_k(z)` (eq. (133)):
`a^{(s)}_k = 2^{1−s} C(s, (s−k)/2)` for `0 < k ≤ s`, `s − k` even, `a^{(s)}_0 = 2^{−s} C(s, s/2)`
for `s` even, and `0` otherwise (the unique expansion; e.g. `z² = (Cheby₀ + Cheby₂)/2`). -/
noncomputable def chebCoeff (s k : ℕ) : ℝ :=
  if k ≤ s ∧ Even (s - k) then
    (if k = 0 then (s.choose (s / 2) : ℝ) / 2 ^ s
     else 2 * (s.choose ((s - k) / 2) : ℝ) / 2 ^ s)
  else 0

/-- `TCheby_{s,d}(z) = ∑_{k=0}^{d} a^{(s)}_k Cheby_k(z)` (eq. (134)); `Cheby_k` is the Chebyshev
polynomial of the first kind (eq. (132)), Mathlib's `Polynomial.Chebyshev.T`. -/
noncomputable def tCheby (s d : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (d + 1), C (chebCoeff s k) * Polynomial.Chebyshev.T ℝ (k : ℤ)

/-- The parameter `w = 36 M² ln(2/ε)` of the proof of Lemma 12.10 (p. 64), rounded up. -/
noncomputable def flatW (ε M : ℝ) : ℕ := ⌈36 * M ^ 2 * Real.log (2 / ε)⌉₊

/-- The parameter `d′ = ⌈√(72 M² ln²(2/ε))⌉` of the proof of Lemma 12.10 (p. 64). -/
noncomputable def flatD' (ε M : ℝ) : ℕ := ⌈Real.sqrt (72 * M ^ 2 * Real.log (2 / ε) ^ 2)⌉₊

/-- The parameter `d = 4((9M + 1) ln(1/ε) + ln 2) + r` of the proof of Lemma 12.10 (p. 64),
rounded up. -/
noncomputable def flatD (ε M : ℝ) (r : ℕ) : ℕ :=
  ⌈4 * ((9 * M + 1) * Real.log (1 / ε) + Real.log 2) + r⌉₊

/-- `Flat_{ε,M,r}(z) = ∑_{k=0}^{d′} b_k · Taylor_d(−(k/w) z)` (eq. (147)), where `b_k` is the
coefficient of `z^k` in `TCheby_{w,d′}` (eq. (138)). -/
noncomputable def flatPoly (ε M : ℝ) (r : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (flatD' ε M + 1),
    C ((tCheby (flatW ε M) (flatD' ε M)).coeff k) *
      (taylorPoly (flatD ε M r)).comp (C (-((k : ℝ) / (flatW ε M : ℝ))) * X)

/-- The generalized binomial coefficient `(a choose k) = a(a−1)⋯(a−k+1)/k!`, `(a choose 0) = 1`
(eq. (10), p. 22). -/
noncomputable def genBinom (a : ℝ) (k : ℕ) : ℝ :=
  (∏ j ∈ Finset.range k, (a - j)) / (k.factorial : ℝ)

/-- `d″ = 4 + (3/2)(ln T + ln(1/ε))` (p. 66), rounded up to an integer upper summation limit. -/
noncomputable def dpp (T : ℕ) (ε : ℝ) : ℕ :=
  ⌈4 + (3 / 2) * (Real.log T + Real.log (1 / ε))⌉₊

/-- `TSqrt(z) = ∑_{k=0}^{d″} (1/2 choose k) (−1/2)^k z^k` (eq. (152)). -/
noncomputable def tsqrt (d : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (d + 1), C (genBinom (1 / 2) k * (-1 / 2) ^ k) * X ^ k

/-- `p₀(z) = 1 − z²` and `p₁(z) = √2 z · TSqrt(z²)` (eq. (153)). -/
noncomputable def pPoly (d : ℕ) (x : Bool) : ℝ[X] :=
  if x then C (Real.sqrt 2) * X * (tsqrt d).comp (X ^ 2) else 1 - X ^ 2

/-- `AKraus_{ε,𝐱}(z₁, …, z_T) = ∑_{k₁,…,k_T=0}^{3d″} (∏_i c^{(x_i)}_{k_i}) ·
Flat_{ε/(2·2^T)}(κ ∑_i k_i z_i / 2)` (eq. (164), with the argument sign of eq. (166)), where
`c^{(x)}_k` are the monomial coefficients of `p_x` (eq. (163)) and `Flat` has the parameters
`(ε/(2·2^T), J M, r)` with `J = ∑_i k_i` (eq. (170a)). -/
noncomputable def AKraus (ε M : ℝ) (r T : ℕ) (x : Fin T → Bool) : MvPolynomial (Fin T) ℝ :=
  ∑ k : Fin T → Fin (3 * dpp T ε + 1),
    MvPolynomial.C (∏ i, (pPoly (dpp T ε) (x i)).coeff (k i)) *
      Polynomial.aeval (∑ i, MvPolynomial.C (kappa * (k i : ℕ) / 2) * MvPolynomial.X i)
        (flatPoly (ε / (2 * 2 ^ T)) ((∑ i, ((k i : ℕ) : ℝ)) * M) r)

/-- A real polynomial evaluated at an operator. -/
noncomputable def polyOp {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℝ[X])
    (W : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Polynomial.aeval W p

/-- `e_x(W)` for a Hermitian operator `W` (continuous functional calculus). -/
noncomputable def eOp {ι : Type} [Fintype ι] [DecidableEq ι] (x : Bool) (W : Matrix ι ι ℂ) :
    Matrix ι ι ℂ :=
  cfc (eFun x) W

/-- `exp(−κ W / 2)` (matrix exponential). -/
noncomputable def expHalf {ι : Type} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℂ) :
    Matrix ι ι ℂ :=
  NormedSpace.exp (-((kappa / 2 : ℝ) : ℂ) • W)

/-- The ordered product `X₁ X₂ ⋯ X_T` (Section 5.1 convention). -/
noncomputable def oprod {ι : Type} [Fintype ι] [DecidableEq ι] {T : ℕ}
    (X : Fin T → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ((List.finRange T).map X).prod

end QMAQCMASpecForr


