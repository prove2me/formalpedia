-- Prove2me | Definitions.hex_af.hex_8a.Def_FourCubesMinimum_FourCubes_Ordered
-- name    : FourCubesMinimum_FourCubes_Ordered
-- status  : Definition
-- author  : @mandolin
-- created : 2026-12-13T20:42:11.204381+00:00
-- url     : https://prove2.me/theorems/af8a03db-1e9b-5836-b49b-419d2a338c9d
-- title:
--   Good order and residues modulo three
-- statement:
--   An ordered integer quadruple (x,y,z,w) has GoodOrder when x+y≡0 mod 3, x+z≡−y−w mod 3, and x+z≠0 mod 3. Defines the residue in {0,1,2}, its signed representative (2 represented by −1), and the quadruple of ordinary residues.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/Ordered.lean

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward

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


