-- Prove2me | Definitions.hex_4e.hex_53.Def_FourCubes_EisensteinNorm
-- name    : FourCubes_EisensteinNorm
-- status  : Definition
-- author  : @mandolin
-- created : 2026-12-11T19:22:14.992512+00:00
-- url     : https://prove2.me/theorems/4e538aac-bee4-57e9-845c-da0441dd78c7
-- title:
--   Eisenstein norm and congruence kernel
-- statement:
--   For an Eisenstein coefficient pair $(a,b)$ representing $a+b\omega$, defines its norm $a^2-ab+b^2$, an integer nearest-quotient helper, the congruence kernel $d\mid a+zb$, and the determinant of two pairs. These are auxiliary definitions used in the norm-direction lemma.
--
--   Source: Wang Mite, A Complete Integer Polynomial Parametrization of the Four-Cube Equation, v1.2, https://hexagonmath.org/2612.00824v1. Human-directed research and AI-assisted Lean development (ChatGPT/Codex); source code Apache-2.0. See the cited fixed repository snapshot. No claim of human peer review or minimality is made here.
-- source:
--   Wang Mite, A Complete Integer Polynomial Parametrization of the Four-Cube Equation, v1.2, https://hexagonmath.org/2612.00824v1; Section 4; https://github.com/mandolin/mandolin-maths-four-cubes-lean/blob/654c1e2b3b4821971a741781142a89a53731413a/FourCubes/EisensteinNorm.lean

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_14.hex_af.Def_FourCubes_Forward
import Definitions.hex_3f.hex_47.Def_FourCubes_CommonFactor

set_option autoImplicit false


/-!
# The Eisenstein norm and congruence direction

The kernel of evaluation at a root of X² + X + 1 modulo d has an element
of least positive norm. Euclidean division shows that this element
generates the kernel. The determinant of two particular multiples gives
the exact norm d without a separate finite-index computation.
-/

namespace FourCubes
namespace Eisenstein

def intNorm (x : Eisenstein ℤ) : ℤ := x.re ^ 2 - x.re*x.im + x.im ^ 2









 def nearest (u n : ℤ) : ℤ := (2*u+n) / (2*n)







 def inKernel (d z : ℤ) (x : Eisenstein ℤ) : Prop :=
  d ∣ x.re + z*x.im









 def det (x y : Eisenstein ℤ) : ℤ := x.re*y.im-x.im*y.re









end Eisenstein
end FourCubes


