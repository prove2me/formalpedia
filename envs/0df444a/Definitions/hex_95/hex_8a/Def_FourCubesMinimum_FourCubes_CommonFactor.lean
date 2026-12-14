-- Prove2me | Definitions.hex_95.hex_8a.Def_FourCubesMinimum_FourCubes_CommonFactor
-- name    : FourCubesMinimum_FourCubes_CommonFactor
-- status  : Definition
-- author  : @mandolin
-- created : 2026-12-13T20:40:51.352642+00:00
-- url     : https://prove2.me/theorems/958a3cc6-646c-5043-9993-0ea925c7d9f1
-- title:
--   Integer content and three recovery gcd factors
-- statement:
--   For integers a,b,c, define igcd and igcd3 by nonnegative integer gcd, and the content of a quadruple by the gcd of its four coordinates. For a triple v=(a,b,c), set h=a−b, P=a²+ab+b², J=c(a+b−c), Q=P−3J, and define the three recovery factors gcd(c,P), gcd(a+b−c,P), gcd(h,a²−ac+c²). These are the data for the exact content theorem.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/CommonFactor.lean

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward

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


