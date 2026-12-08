-- Prove2me | Definitions.hex_bb.hex_43.Def_TrotterError_Suzuki
-- name    : TrotterError_Suzuki
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:58:39.603848+00:00
-- url     : https://prove2.me/theorems/bb431b98-d57c-515d-a137-d17f596d13f7
-- title:
--   Real-time evolution e^{−itH}, the Lie-Trotter formula S₁, the Suzuki formulas S₂ and S₄ of (14)
-- statement:
--   `U t H` $=e^{-itH}$. For summands $H_1,\dots,H_\Gamma$: $S_1(t)=\prod_{\gamma=1}^{\Gamma}e^{-itH_\gamma}=e^{-itH_\Gamma}\cdots e^{-itH_1}$; $S_2(t)=e^{-i\frac t2H_1}\cdots e^{-i\frac t2H_\Gamma}e^{-i\frac t2H_\Gamma}\cdots e^{-i\frac t2H_1}$; $S_4(t)=S_2(u_2t)^2S_2((1-4u_2)t)S_2(u_2t)^2$ with $u_2=1/(4-4^{1/3})$. For two summands $H_1=A$, $H_2=B$ this is (305): $S_2(t)=e^{-i\frac t2A}e^{-itB}e^{-i\frac t2A}$.
--
--   **Formalization Note** The published `HamSimTradeoff_AncillaDepth_Suzuki` was not reused: its second-order formula has the last summand leftmost (the opposite of (14)) and carries weights $\alpha_j$.
-- source:
--   Childs, Su, Tran, Wiebe, Zhu, A Theory of Trotter Error, arXiv:1912.08854v3, (13)-(14) p. 12, Propositions 15-16 pp. 38-39, (305) p. 71

import Definitions.hex_a9.hex_6f.Def_TrotterError_Basic

open scoped Matrix.Norms.L2Operator

namespace TrotterError

noncomputable section

/-! # Real-time evolutions and the Lie-Trotter and Suzuki formulas
(arXiv:1912.08854v3, (13)-(14) p. 12, Section 5 pp. 37-39, (305) p. 71) -/

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The real-time evolution `e^{−itH}` (Sections 4-5, Appendix J): `eT t (−i H)`. -/
def U (t : ℝ) (H : Op ι) : Op ι := eT t (-Complex.I • H)

/-- The first-order Lie-Trotter formula in real time, Proposition 15 (p. 38):
`S₁(t) = ∏_{γ=1}^{Γ} e^{−itH_γ} = e^{−itH_Γ} ⋯ e^{−itH_1}` (convention (6)). -/
def S1 {Γ : ℕ} (H : Fin Γ → Op ι) (t : ℝ) : Op ι := lprod (fun γ => U t (H γ))

/-- The second-order Suzuki formula (14), in real time (Proposition 16, p. 39):
`S₂(t) = ∏_{γ=Γ}^{1} e^{−i(t/2)H_γ} ∏_{γ=1}^{Γ} e^{−i(t/2)H_γ}
 = e^{−i(t/2)H_1} ⋯ e^{−i(t/2)H_Γ} e^{−i(t/2)H_Γ} ⋯ e^{−i(t/2)H_1}`. -/
def S2 {Γ : ℕ} (H : Fin Γ → Op ι) (t : ℝ) : Op ι :=
  rprod (fun γ => U (t / 2) (H γ)) * lprod (fun γ => U (t / 2) (H γ))

/-- `u₂ = 1 / (4 − 4^{1/3})` ((14) with `k = 2`, p. 12; (305), p. 71). -/
def u2 : ℝ := 1 / (4 - (4 : ℝ) ^ ((1 : ℝ) / 3))

/-- The fourth-order Suzuki formula (14), in real time:
`S₄(t) = S₂(u₂t)² S₂((1 − 4u₂)t) S₂(u₂t)²`. For two summands `H = ![A, B]` this is (305), p. 71:
`S₂(t) = e^{−i(t/2)A} e^{−itB} e^{−i(t/2)A}` (the two middle factors `e^{−i(t/2)B}` merge). -/
def S4 {Γ : ℕ} (H : Fin Γ → Op ι) (t : ℝ) : Op ι :=
  S2 H (u2 * t) ^ 2 * S2 H ((1 - 4 * u2) * t) * S2 H (u2 * t) ^ 2

end

end TrotterError


