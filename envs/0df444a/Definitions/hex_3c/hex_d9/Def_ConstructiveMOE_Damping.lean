-- Prove2me | Definitions.hex_3c.hex_d9.Def_ConstructiveMOE_Damping
-- name    : ConstructiveMOE_Damping
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:34:30.92341+00:00
-- url     : https://prove2.me/theorems/3cd9ba50-27c2-5197-a9a7-efa5443028aa
-- title:
--   The damping operator $F=(I+R)^{-1}$, $R=\sum_q(T_{A_q}/L)^{2m}$ (3.13), the channel form (1.3)/(1.6) and the channel $\Phi$
-- statement:
--   For an integer $\eta$ and a constant $L$,
--   $$R:=\sum_{q\in\{-\eta,\dots,\eta\}^r\setminus\{0\}}\Big(\frac{T_{A_q}}L\Big)^{2m},\qquad F:=(I+R)^{-1}\qquad(3.13).$$
--   For matrices $W=(W_s)_{s\in\iota}$ and $F$, with $K=|\iota|$, the channel of the form (1.3)/(1.6) is
--   $$[\Phi(\rho)]_{st}=\frac1K\operatorname{Tr}(W_sF\rho FW_t^*)+\frac{\delta_{st}}K\operatorname{Tr}((I-F^2)\rho).$$
--   The channel $\Phi:M_d(\mathbb C)\to M_k(\mathbb C)$ of (1.3) is this map with $W=(U_j)_{j=1}^k$ and the $F$ of (3.13).
--
--   **Formalization Note** The sum in (3.13) runs over the integer vectors $q$, as printed. The matrix inverse is Mathlib's `Matrix.inv` ($I+R$ is invertible because $R\ge0$).
-- source:
--   L. Shou, A. V. Gorshkov, A constructive violation of additivity of minimum output von Neumann entropy, arXiv:2609.23946v2, Section 3.2, p. 8, (3.13); Theorem 1.1, p. 2, (1.3)

import Mathlib
import Definitions.hex_eb.hex_d6.Def_ConstructiveMOE_Channel
import Definitions.hex_6b.hex_f6.Def_ConstructiveMOE_TA
import Definitions.hex_b1.hex_e6.Def_ConstructiveMOE_Net

open Matrix

/-!
# The damping operator `F = (I + R)^{−1}` (3.13) and the channel `Φ` (1.3)

Shou–Gorshkov, arXiv:2609.23946v2, Section 3.2, p. 8, (3.13); Theorem 1.1, p. 2, (1.3).

* `R := Σ_{q ∈ {−η,…,η}^r \ {0}} (T_{A_q}/L)^{2m}` (3.13), a sum over the integer coordinate vectors
  `q` as printed (two `q` giving the same net point each contribute), and `F := (I + R)^{−1}`.
* For a family `W = (W_s)_{s ∈ ι}` of `D × D` matrices, `K = |ι|`, and a matrix `F`, the channel of
  the form (1.3)/(1.6):
  `[Φ(ρ)]_st = (1/K) Tr(W_s F ρ F W_t*) + (δ_st/K) Tr((I − F²)ρ)`.
* `Φ : M_d(C) → M_k(C)` (1.3) is this channel with `W = (U_j)_j` and the `F` of (3.13), for the
  Section 3 parameters `k`, `m`, `η`, `L`.
-/

namespace ConstructiveMOE

noncomputable section

/-- `R := Σ_{q ∈ {−η,…,η}^r \ {0}} (T_{A_q}/L)^{2m}` (3.13), summed over integer vectors `q`. -/
def Rdamp (k m η : ℕ) [NeZero k] (L : ℝ) : Matrix (SLmod k m) (SLmod k m) ℂ :=
  ∑ q ∈ qBox (Fin k) η, ((L : ℂ)⁻¹ • TA k m (Aq q)) ^ (2 * m)

/-- The damping operator `F := (I + R)^{−1}` (3.13). -/
def Fdamp (k m η : ℕ) [NeZero k] (L : ℝ) : Matrix (SLmod k m) (SLmod k m) ℂ :=
  (1 + Rdamp k m η L)⁻¹

/-- The channel of the form (1.3)/(1.6): `[Φ(ρ)]_st = (1/K) Tr(W_s F ρ F W_t*) + (δ_st/K) Tr((I − F²)ρ)`,
`K = |ι|`. -/
def dampedChannel {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    (W : ι → Matrix n n ℂ) (F : Matrix n n ℂ) (ρ : Matrix n n ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun s t =>
    (Fintype.card ι : ℂ)⁻¹ * (W s * F * ρ * F * (W t)ᴴ).trace +
      if s = t then (Fintype.card ι : ℂ)⁻¹ * ((1 - F * F) * ρ).trace else 0

/-- The channel `Φ : M_d(C) → M_k(C)` of (1.3),
`[Φ(ρ)]_ij = (1/k) Tr(U_i F ρ F U_j*) + (δ_ij/k) Tr((I_d − F²)ρ)`, with the `U_j` of (3.3) and the
`F` of (3.13), for Section 3 parameters `k`, `m`, `η`, `L`. -/
def Phi (k m η : ℕ) [NeZero k] (L : ℝ) :
    Matrix (SLmod k m) (SLmod k m) ℂ → Matrix (Fin k) (Fin k) ℂ :=
  dampedChannel (Ugen k m) (Fdamp k m η L)

end

end ConstructiveMOE


