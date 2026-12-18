-- Prove2me | Definitions.hex_e0.hex_7f.Def_TimePriorityAuction_IsTypeSymFOC
-- name    : TimePriorityAuction_IsTypeSymFOC
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:14:33.676269+00:00
-- url     : https://prove2.me/theorems/e07f32c5-cb85-5351-98c7-190270cdc323
-- title:
--   Appendix A.6 type-symmetric first-order system with a real number of winners
-- statement:
--   For real $n_w$, $n_l:=N-n_w$, $K:=n_wk_w+n_lk_l$, $E:=e^{-\lambda Tn_wk_w}$, the system is
--   $C=V\big[\frac{n_w-1}{n_w^2k_w}(1-\frac{n_lk_l}{K}E)+\frac1{n_w}(\frac{n_lk_l}{K^2}+\lambda T\frac{n_lk_l}{K})E\big]$ and $C=V\frac{n_wk_w+(n_l-1)k_l}{K^2}E$. `focLoserValue` is $u_l=V(k_l/K)E-Ck_l$. For integer $n_w$ its interior solutions are the interior type-symmetric equilibria of the multi-winner game.
-- source:
--   arXiv:2512.10094v3, Appendix A.6, p. 41

import Mathlib

set_option autoImplicit false

namespace TimePriorityAuction

/-- The type-symmetric first-order system of the multi-winner game with linear costs
(arXiv:2512.10094v3, Appendix A.6, p. 41), with the number of winners `nw` a real parameter and
`nl := N − nw`. With `K := nw kw + nl kl` and `E := exp(−λ T nw kw)`:
* winner: `C = V [ (nw − 1)/(nw² kw) · (1 − (nl kl / K) E) + (1/nw) (nl kl / K² + λT · nl kl / K) E ]`;
* loser:  `C = V · (nw kw + (nl − 1) kl) / K² · E`.
For an integer `nw` its solutions with `kl, kw > 0` are the interior type-symmetric equilibria
of the continuation game. -/
def IsTypeSymFOC (N : ℕ) (V C lam T nw : ℝ) (kl kw : ℝ) : Prop :=
  C = V * ((nw - 1) / (nw ^ 2 * kw) *
        (1 - ((N : ℝ) - nw) * kl / (nw * kw + ((N : ℝ) - nw) * kl) *
          Real.exp (-(lam * T * nw * kw))) +
      (1 / nw) * (((N : ℝ) - nw) * kl / (nw * kw + ((N : ℝ) - nw) * kl) ^ 2 +
        lam * T * (((N : ℝ) - nw) * kl / (nw * kw + ((N : ℝ) - nw) * kl))) *
        Real.exp (-(lam * T * nw * kw))) ∧
  C = V * ((nw * kw + ((N : ℝ) - nw - 1) * kl) / (nw * kw + ((N : ℝ) - nw) * kl) ^ 2 *
        Real.exp (-(lam * T * nw * kw)))

/-- The loser payoff `u_l = V (kl / K) E − C kl` along the system (real `nw`, `nl = N − nw`). -/
noncomputable def focLoserValue (N : ℕ) (V C lam T nw : ℝ) (kl kw : ℝ) : ℝ :=
  V * (kl / (nw * kw + ((N : ℝ) - nw) * kl) * Real.exp (-(lam * T * nw * kw))) - C * kl

end TimePriorityAuction


