-- Prove2me | Definitions.hex_4d.hex_5f.Def_RegChannelRenyi_ChannelDiv
-- name    : RegChannelRenyi_ChannelDiv
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:39:40.877924+00:00
-- url     : https://prove2.me/theorems/4d5f4b1e-6375-5693-8a45-2e54df80ee16
-- title:
--   Stabilized channel divergence (7), regularized channel divergence (8) and the channel max-divergence
-- statement:
--   For linear maps $E,F:L(A)\to L(B)$ ($E$ CPTP and $F$ CP in the paper):
--
--   - $D_\alpha(E\|F)=\sup_{|\psi\rangle_{RA}}D_\alpha(E_R(\psi)\|F_R(\psi))$ (7), over every finite reference $R=\mathbb C^{k+1}$ and unit vector $\psi$ on $R\otimes A$;
--   - $D^\infty_\alpha(E\|F)=\sup_{n\ge1}\frac1nD_\alpha(E^{\otimes n}\|F^{\otimes n})$ (8); $D^\infty(E\|F)$ is the case $\alpha=1$ ($D_1=D$);
--   - $D_{\max}(E\|F)=D_{\max}(J_E\|J_F)$.
--
--   All values are in $[-\infty,+\infty]$.
-- source:
--   Schmitt and Sutter, arXiv:2609.29885v1, Equations (7)-(8), pp. 2-3; D_max(E‖F) = D_max(J_E‖J_F), p. 3

import Mathlib
import Definitions.hex_67.hex_bd.Def_RegChannelRenyi_Divergence

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap

noncomputable section

open Classical

/-!
Stabilized and regularized channel divergences (Schmitt–Sutter, arXiv:2609.29885v1, Equations
(7)-(8), pp. 2-3, and the channel max-divergence, p. 3).

* `stabDiv α E F = sup_{|ψ⟩_{RA}} D_α(E_R(ψ)‖F_R(ψ))` (7): the supremum runs over every finite
  reference `R = ℂ^{k+1}` (`k : ℕ`, dimension unrestricted) and every unit vector `ψ` on `R ⊗ A`.
* `regDiv α E F = sup_{n ≥ 1} (1/n) D_α(E^{⊗n}‖F^{⊗n})` (8) (the supremum form of (8)).
  `regDiv 1 E F = D^∞(E‖F)` is the regularized channel relative entropy, since `D_1 = D`.
* `channelDmax E F = D_max(J_E‖J_F)` (p. 3).

The second argument `F` is an arbitrary linear map (in the paper: completely positive); values are
in `EReal`, so negative values (e.g. `F = cE`) and `+∞` (`J_E ≪̸ J_F`) are represented.
-/

namespace RegChannelRenyi

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- Stabilized channel divergence `D_α(E‖F)`, Equation (7) (`D_1(E‖F) = D(E‖F)`). -/
def stabDiv (α : ℝ) (E F : MatrixMap a b ℂ) : EReal :=
  ⨆ (k : ℕ) (ψ : Fin (k + 1) × a → ℂ) (_ : IsUnitVec ψ),
    renyiDiv α (idTensor (Fin (k + 1)) E (pureState ψ)) (idTensor (Fin (k + 1)) F (pureState ψ))

/-- Regularized channel divergence `D^∞_α(E‖F) = sup_{n≥1} (1/n) D_α(E^{⊗n}‖F^{⊗n})`,
Equation (8); `regDiv 1` is `D^∞(E‖F)`. -/
def regDiv (α : ℝ) (E F : MatrixMap a b ℂ) : EReal :=
  ⨆ (n : ℕ) (_ : 1 ≤ n), (((1 : ℝ) / n : ℝ) : EReal) * stabDiv α (tensorPow E n) (tensorPow F n)

/-- Regularized channel relative entropy `D^∞(E‖F)`. -/
abbrev regRelEnt (E F : MatrixMap a b ℂ) : EReal :=
  regDiv 1 E F

/-- Channel max-relative entropy `D_max(E‖F) = D_max(J_E‖J_F)` (p. 3). -/
def channelDmax (E F : MatrixMap a b ℂ) : EReal :=
  dmax (choi E) (choi F)

end RegChannelRenyi


