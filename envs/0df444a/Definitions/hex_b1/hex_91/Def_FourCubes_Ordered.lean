-- Prove2me | Definitions.hex_b1.hex_91.Def_FourCubes_Ordered
-- name    : FourCubes_Ordered
-- status  : Definition
-- author  : @mandolin
-- created : 2026-12-11T19:12:25.138077+00:00
-- url     : https://prove2.me/theorems/b19142db-34f3-5fd8-aa33-56c5fc1fcb16
-- title:
--   Good order for an integer four-cube solution
-- statement:
--   For an ordered integer quadruple $(x,y,z,w)$, GoodOrder means $x+y\equiv0\pmod3$, $x+z\equiv-y-w\pmod3$, and $x+z\not\equiv0\pmod3$. Includes residue helpers for proving that one of the three cyclic orders has this property.
--
--   Source: Wang Mite, A Complete Integer Polynomial Parametrization of the Four-Cube Equation, v1.2, https://hexagonmath.org/2612.00824v1. Human-directed research and AI-assisted Lean development (ChatGPT/Codex); source code Apache-2.0. See the cited fixed repository snapshot. No claim of human peer review or minimality is made here.
-- source:
--   Wang Mite, A Complete Integer Polynomial Parametrization of the Four-Cube Equation, v1.2, https://hexagonmath.org/2612.00824v1; Section 2; https://github.com/mandolin/mandolin-maths-four-cubes-lean/blob/654c1e2b3b4821971a741781142a89a53731413a/FourCubes/Ordered.lean

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_14.hex_af.Def_FourCubes_Forward

set_option autoImplicit false


namespace FourCubes
namespace Recovery

/-- The normalization of the order in Section 2 of the preprint. -/
def GoodOrder (q : Quadruple ℤ) : Prop :=
  q.x + q.y ≡ 0 [ZMOD 3] ∧
  q.x + q.z ≡ -q.y - q.w [ZMOD 3] ∧
  ¬ q.x + q.z ≡ 0 [ZMOD 3]

 def res (x : ℤ) : Fin 3 :=
  ⟨(x % 3).toNat, by
    have h₀ := Int.emod_nonneg x (by decide : (3 : ℤ) ≠ 0)
    have h₁ := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 3)
    omega⟩





 def signed (a : Fin 3) : ℤ := if a.val = 2 then -1 else a.val









 def fromResidues (a b c d : Fin 3) : Quadruple ℤ :=
  ⟨a.val,b.val,c.val,d.val⟩







end Recovery
end FourCubes


