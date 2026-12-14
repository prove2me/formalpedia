-- Prove2me | Definitions.hex_f4.hex_1e.Def_FourCubesMinimum_FourCubes_MinimumCotangent
-- name    : FourCubesMinimum_FourCubes_MinimumCotangent
-- status  : Definition
-- author  : @mandolin
-- created : 2026-12-13T20:41:43.978516+00:00
-- url     : https://prove2.me/theorems/f41ef7b9-12a3-5408-9e30-cad159630be5
-- title:
--   Six Eisenstein base points and determinants
-- statement:
--   Defines the six explicit triples over the integral Eisenstein ring used in Section 2 of the minimum-parameter argument. For any three indices the determinant of their three triples, interpreted as rows, is defined by the usual signed cubic expansion.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumCotangent.lean

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward

set_option autoImplicit false


namespace FourCubes.Minimum

variable {K A V : Type*} [Field K] [CommRing A] [Algebra K A]
  [AddCommGroup V] [Module K V]






/-- The six base points in Section 2, in the integral Eisenstein basis. -/
def minimumBasePoint : Fin 6 → Triple (Eisenstein ℤ) :=
  ![⟨⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩,
    ⟨⟨-1, -1⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩,
    ⟨⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩⟩,
    ⟨⟨-1, -1⟩, ⟨1, 0⟩, ⟨0, -1⟩⟩,
    ⟨⟨0, -1⟩, ⟨0, -1⟩, ⟨1, 0⟩⟩,
    ⟨⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 0⟩⟩]

def minimumBaseDet (i j k : Fin 6) : Eisenstein ℤ :=
  let ⟨a, b, c⟩ := minimumBasePoint i
  let ⟨d, e, f⟩ := minimumBasePoint j
  let ⟨g, h, l⟩ := minimumBasePoint k
  a * (e*l - f*h) - b * (d*l - f*g) + c * (d*h - e*g)










end FourCubes.Minimum


