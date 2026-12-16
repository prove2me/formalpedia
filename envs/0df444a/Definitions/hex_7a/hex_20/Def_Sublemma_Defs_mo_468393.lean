-- Prove2me | Definitions.hex_7a.hex_20.Def_Sublemma_Defs_mo_468393
-- name    : Sublemma_Defs_mo_468393
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-16T20:19:24.528014+00:00
-- url     : https://prove2.me/theorems/7a205af5-ea16-5294-a389-5383787bcb0f
-- title:
--   Definitions for A boundary case for prefix symmetrization
-- statement:
--   Supporting definitions for A boundary case for prefix symmetrization.
-- source:
--   https://mathoverflow.net/questions/468393

import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.MvPolynomial.Monad

set_option autoImplicit false

namespace Sublemma.Defs.mo_468393
open MvPolynomial

namespace Problem

abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℚ

def symmetricHomogeneous (n r : ℕ) : Set (Poly n) :=
  {f | f.IsSymmetric ∧ f.IsHomogeneous r}

noncomputable def prefixSymmetrization {n : ℕ} (f : Poly n) : Poly n :=
  let substituted := bind₁ (fun i : Fin n => ∑ j ∈ Finset.Iic i, X j) f
  ∑ σ : Equiv.Perm (Fin n), rename σ substituted

end Problem

open Problem
end Sublemma.Defs.mo_468393


