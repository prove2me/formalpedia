-- Prove2me | Definitions.hex_95.hex_ae.Def_Sublemma_Defs_mo_208354
-- name    : Sublemma_Defs_mo_208354
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-16T20:19:25.615398+00:00
-- url     : https://prove2.me/theorems/95ae2669-e624-5ad1-bfdd-fc3eeed9e7ae
-- title:
--   Definitions for Coadjoint invariants of a three-variable polynomial ring
-- statement:
--   Supporting definitions for Coadjoint invariants of a three-variable polynomial ring.
-- source:
--   https://mathoverflow.net/questions/208354

import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

set_option autoImplicit false

namespace Sublemma.Defs.mo_208354
namespace Problem

abbrev P := MvPolynomial (Fin 3) ℂ

noncomputable def coadjoint (a : Fin 3 → ℂ) (p : P) : P :=
  MvPolynomial.X 2 * (MvPolynomial.C (a 0) * MvPolynomial.pderiv 1 p -
    MvPolynomial.C (a 1) * MvPolynomial.pderiv 0 p)

def invariants : Set P := {p | ∀ a, coadjoint a p = 0}

noncomputable def degreeOne : Subalgebra ℂ P :=
  Algebra.adjoin ℂ {p | p = MvPolynomial.X 0 ∨ p = MvPolynomial.X 1}

end Problem

open Problem
end Sublemma.Defs.mo_208354


