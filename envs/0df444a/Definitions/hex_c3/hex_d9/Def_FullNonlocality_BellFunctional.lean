-- Prove2me | Definitions.hex_c3.hex_d9.Def_FullNonlocality_BellFunctional
-- name    : FullNonlocality_BellFunctional
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:38:36.64972+00:00
-- url     : https://prove2.me/theorems/c3d9db1f-fdd5-5847-8c91-469db99dfc50
-- title:
--   Bell functionals $I(p)=\sum I_{abxy}p(a,b|x,y)$ and the zero-pattern coefficients (8) (Sec. II B, p. 3)
-- statement:
--   A **Bell functional** with real coefficients $\{I_{abxy}\}$ is the linear functional $I(p)=\sum_{a,b,x,y}I_{abxy}\,p(a,b|x,y)$ (Eq. (7)). For a distribution $p_Q$, the **zero-pattern coefficients** of Eq. (8) are
--   $$I_{abxy}=\begin{cases}0 & p_Q(a,b|x,y)>0,\\ -1 & p_Q(a,b|x,y)=0.\end{cases}$$
--
--   **Formalization Note** The coefficient is $-1$ where $p_Q=0$ and $0$ elsewhere; for a behaviour ($p_Q\ge0$) "elsewhere" is exactly $p_Q>0$.
-- source:
--   Renner, Lobo, Konderak, Augusiak, Acín, arXiv:2604.26605v1, Sec. II B, Eqs. (7)-(8), p. 3

import Mathlib

set_option autoImplicit false

/-!
Bell functionals (Renner, Lobo, Konderak, Augusiak, Acín, arXiv:2604.26605v1, Sec. II B,
Eqs. (7)-(8), p. 3).
-/

namespace FullNonlocality

variable {n n' mA mB : ℕ}

/-- The Bell functional `I(p) = ∑_{a,b,x,y} I_{abxy} p(a, b|x, y)` of Eq. (7), p. 3, with real
coefficients `I a b x y`. -/
def bellValue (I p : Fin mA → Fin mB → Fin n → Fin n' → ℝ) : ℝ :=
  ∑ a, ∑ b, ∑ x, ∑ y, I a b x y * p a b x y

/-- The coefficients of Eq. (8), p. 3, built from the zero pattern of `pQ`:
`I_{abxy} = 0` if `pQ(a, b|x, y) > 0` and `−1` if `pQ(a, b|x, y) = 0` (for a behaviour `pQ ≥ 0`,
"`pQ > 0`" is "`pQ ≠ 0`"). -/
noncomputable def zeroPatternCoeffs (pQ : Fin mA → Fin mB → Fin n → Fin n' → ℝ) :
    Fin mA → Fin mB → Fin n → Fin n' → ℝ :=
  fun a b x y => if pQ a b x y = 0 then -1 else 0

end FullNonlocality


