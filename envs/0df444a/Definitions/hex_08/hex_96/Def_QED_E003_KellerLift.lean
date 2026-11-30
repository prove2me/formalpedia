-- Prove2me | Definitions.hex_08.hex_96.Def_QED_E003_KellerLift
-- name    : QED_E003_KellerLift
-- status  : Definition
-- author  : @nirsi_math
-- created : 2026-11-29T01:21:23.131025+00:00
-- url     : https://prove2.me/theorems/0896ca2a-5172-50a3-9e64-e03bdccf29d5
-- title:
--   QED-E003 explicit weighted Keller lift
-- statement:
--   The explicit one-variable weighted lift used in the QED-E003 construction. For a parameter $\lambda$ satisfying $(1+\lambda)^n-\lambda^n-n\lambda^{n-1}=0$, it sets $p(w)=n(w+\lambda)^{n-1}-n\lambda^{n-1}$, $c=-p(1)$, and $q$ the antiderivative of $wp'(w)/c$ with $q(0)=0$. The map is $F=(\alpha/x^2,\beta/x,x\gamma)$ on $\mathbb{C}^3$, where $v=xy$, $t=x^2z$, $u=1+v$, $\gamma=1+av+t$, $w=u\gamma$, $\beta=c+p(w)/\gamma$, $\alpha=u+q(w)/\gamma^2$, and $a=-(1+\kappa)/(2+\kappa)$ with $\kappa=p'(1)/c$. The primitive element of the quotient cover is $w+\lambda$.
-- source:
--   algal/jacobianfun, RESEARCH.md, Sections 3 and 5 (https://raw.githubusercontent.com/algal/jacobianfun/main/RESEARCH.md); QED-E003, https://floration.github.io/QED/#QED-E003

import Mathlib
import Definitions.hex_12.hex_61.Def_QED_E003

/-! QED-E003: the explicit weighted one-variable lift.

This file packages the construction of a Keller map whose quotient cover is the
generic trinomial `X ^ n - P * X + Q`.  The construction is the one-variable
weighted lift of `algal/jacobianfun`, RESEARCH.md, Sections 3 and 5, specialized
to the parameter `p(w) = n (w + lam) ^ (n - 1) - n lam ^ (n - 1)` with
`(1 + lam) ^ n - lam ^ n - n lam ^ (n - 1) = 0`.

The map is

`F = (alpha / x ^ 2, beta / x, x * gamma)`,

where `v = x * y`, `t = x ^ 2 * z`, `u = 1 + v`,
`gamma = 1 + a * v + t`, `w = u * gamma`,
`beta = c + p(w) / gamma` and `alpha = u + q(w) / gamma ^ 2`.
The divisions are implemented by `MvPolynomial.divMonomial`, so the definition
is total; the lemmas about the construction record that the remainders vanish.
-/

namespace OpenProblems.QEDE003
noncomputable section

/-- The one-variable polynomial `p(w) = n (w + lam) ^ (n - 1)
- n lam ^ (n - 1)`. -/
def liftP (n : ℕ) (lam : ℂ) : Polynomial ℂ :=
  Polynomial.C (n : ℂ) * (Polynomial.X + Polynomial.C lam) ^ (n - 1) -
    Polynomial.C ((n : ℂ) * lam ^ (n - 1))

/-- The determinant normalization `c = -p(1)`. -/
def liftC (n : ℕ) (lam : ℂ) : ℂ :=
  - (liftP n lam).eval 1

/-- The polynomial `q` with `q(0) = 0` and `q'(w) = w p'(w) / c`. -/
def liftQ (n : ℕ) (lam : ℂ) : Polynomial ℂ :=
  Polynomial.C (((n - 1 : ℕ) : ℂ) / liftC n lam) *
      ((Polynomial.X + Polynomial.C lam) ^ n - Polynomial.C (lam ^ n)) -
    Polynomial.C (((n : ℂ) * lam) / liftC n lam) *
      ((Polynomial.X + Polynomial.C lam) ^ (n - 1) - Polynomial.C (lam ^ (n - 1)))

/-- The logarithmic derivative `kappa = p'(1) / c`. -/
def liftKappa (n : ℕ) (lam : ℂ) : ℂ :=
  (liftP n lam).derivative.eval 1 / liftC n lam

/-- The coefficient `a = -(1 + kappa) / (2 + kappa)` of the weighted lift. -/
def liftA (n : ℕ) (lam : ℂ) : ℂ :=
  - (1 + liftKappa n lam) / (2 + liftKappa n lam)

/-- The polynomial `p(w) / w`. -/
def liftP1 (n : ℕ) (lam : ℂ) : Polynomial ℂ :=
  (liftP n lam).divByMonic Polynomial.X

/-- The polynomial `q(w) / w ^ 2`. -/
def liftQ2 (n : ℕ) (lam : ℂ) : Polynomial ℂ :=
  (liftQ n lam).divByMonic (Polynomial.X ^ 2)

/-- The source variables `x = x₁`, `y = x₂`, `z = x₃`. -/
def liftX : Poly3 := MvPolynomial.X 0
def liftY : Poly3 := MvPolynomial.X 1
def liftZ : Poly3 := MvPolynomial.X 2

/-- `v = x y`. -/
def liftV : Poly3 := liftX * liftY

/-- `t = x ^ 2 z`. -/
def liftT : Poly3 := liftX ^ 2 * liftZ

/-- `u = 1 + v`. -/
def liftU : Poly3 := 1 + liftV

/-- `gamma = 1 + a v + t`. -/
def liftGamma (n : ℕ) (lam : ℂ) : Poly3 :=
  1 + MvPolynomial.C (liftA n lam) * liftV + liftT

/-- `w = u gamma`. -/
def liftW (n : ℕ) (lam : ℂ) : Poly3 :=
  liftU * liftGamma n lam

/-- `beta = c + p(w) / gamma`. -/
def liftBeta (n : ℕ) (lam : ℂ) : Poly3 :=
  MvPolynomial.C (liftC n lam) +
    liftU * Polynomial.aeval (liftW n lam) (liftP1 n lam)

/-- `alpha = u + q(w) / gamma ^ 2`. -/
def liftAlpha (n : ℕ) (lam : ℂ) : Poly3 :=
  liftU + liftU ^ 2 * Polynomial.aeval (liftW n lam) (liftQ2 n lam)

/-- The weighted lift `F = (alpha / x ^ 2, beta / x, x gamma)`. -/
def kellerLift (n : ℕ) (lam : ℂ) : Fin 3 → Poly3 :=
  ![MvPolynomial.divMonomial (liftAlpha n lam) (Finsupp.single 0 2),
    MvPolynomial.divMonomial (liftBeta n lam) (Finsupp.single 0 1),
    liftX * liftGamma n lam]

/-- The primitive element `alpha = w + lam` of the quotient cover. -/
def kellerAlpha (n : ℕ) (lam : ℂ) : K3 :=
  algebraMap Poly3 K3 (liftW n lam + MvPolynomial.C lam)

/-- The goodness conditions on the parameter `lam` used by the lift. -/
def GoodLambda (n : ℕ) (lam : ℂ) : Prop :=
  (1 + lam) ^ n - lam ^ n - (n : ℂ) * lam ^ (n - 1) = 0 ∧
    liftC n lam ≠ 0 ∧ liftKappa n lam ≠ -2

end
end OpenProblems.QEDE003


