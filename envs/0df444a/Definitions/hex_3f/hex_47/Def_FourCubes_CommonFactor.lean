-- Prove2me | Definitions.hex_3f.hex_47.Def_FourCubes_CommonFactor
-- name    : FourCubes_CommonFactor
-- status  : Definition
-- author  : @mandolin
-- created : 2026-12-11T18:50:31.876803+00:00
-- url     : https://prove2.me/theorems/3f478364-7c39-5795-a666-76b1fc1ee9f7
-- title:
--   Integer content and the three recovery factors
-- statement:
--   Defines $\gcd(a,b,c)=\gcd(a,\gcd(b,c))$ using the nonnegative integer gcd, the content of a quadruple, and recovery quantities for $v=(a,b,c)$: $h=a-b$, $P=a^2+ab+b^2$, $J=c(a+b-c)$, $Q=P-3J$, and $d_1=\gcd(c,P)$, $d_2=\gcd(a+b-c,P)$, $d_3=\gcd(h,a^2-ac+c^2)$. These quantities encode the exact common-factor theorem.
--
--   Source: Wang Mite, A Complete Integer Polynomial Parametrization of the Four-Cube Equation, v1.2, https://hexagonmath.org/2612.00824v1. Human-directed research and AI-assisted Lean development (ChatGPT/Codex); source code Apache-2.0. See the cited fixed repository snapshot. No claim of human peer review or minimality is made here.
-- source:
--   Wang Mite, A Complete Integer Polynomial Parametrization of the Four-Cube Equation, v1.2, https://hexagonmath.org/2612.00824v1; Section 3; https://github.com/mandolin/mandolin-maths-four-cubes-lean/blob/654c1e2b3b4821971a741781142a89a53731413a/FourCubes/CommonFactor.lean

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_14.hex_af.Def_FourCubes_Forward

set_option autoImplicit false


/-!
# The exact content of the auxiliary cubic

Here "content" means the positive gcd of the coordinates at an integer point.
The identities and gcd computations are in the ordinary integers.
-/

namespace FourCubes

def igcd (a b : ℤ) : ℤ := Int.gcd a b

def igcd3 (a b c : ℤ) : ℤ := igcd a (igcd b c)




























namespace Quadruple

def content (x : Quadruple ℤ) : ℤ := igcd (igcd x.x x.y) (igcd x.z x.w)









end Quadruple

namespace Recovery

def height (v : Triple ℤ) : ℤ := v.a - v.b
def p (v : Triple ℤ) : ℤ := Eisenstein.norm v.a v.b
def j (v : Triple ℤ) : ℤ := v.c * (v.a + v.b - v.c)
def q (v : Triple ℤ) : ℤ := p v - 3 * j v
def tailNorm (v : Triple ℤ) : ℤ := v.a ^ 2 - v.a * v.c + v.c ^ 2

def d1 (v : Triple ℤ) : ℤ := igcd v.c (p v)
def d2 (v : Triple ℤ) : ℤ := igcd (v.a + v.b - v.c) (p v)
def d3 (v : Triple ℤ) : ℤ := igcd (height v) (tailNorm v)





























end Recovery
end FourCubes


