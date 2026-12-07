-- Prove2me | Definitions.hex_2d.hex_cb.Def_WeilConjectures_CurveTrace_PerfectShiftedComplex
-- name    : WeilConjectures_CurveTrace_PerfectShiftedComplex
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:07:45.622745+00:00
-- url     : https://prove2.me/theorems/2dcb678d-4c97-5774-b088-eeb710c2629b
-- title:
--   The terms of a shifted complex of modules, and their finiteness and projectivity
-- statement:
--   Let $R$ be a ring, $C$ a cochain complex of $R$-modules indexed by $\mathbb Z$ and $s$ an integer. Write $C[s]$ for the shifted complex.
--
--   - `shiftedModuleXEquiv`: for every integer $q$, the $R$-linear isomorphism $C[s]^q\cong C^{q+s}$.
--   - `shiftedComplex_finite`: if all terms of $C$ are finite $R$-modules, so are the terms of $C[s]$.
--   - `shiftedComplex_projective`: if all terms of $C$ are projective $R$-modules, so are the terms of $C[s]$.
--
--   **Formalization Note.** The shift is Mathlib's `C⟦s⟧`; the ring $R$ need not be commutative.
-- source:
--   Auxiliary statement of this formalization (standard homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Finiteness.Projective
set_option autoImplicit false

noncomputable section

set_option autoImplicit false

open CategoryTheory HomologicalComplex

namespace WeilConjectures.CurveTrace

variable {R : Type*} [Ring R] (C : CochainComplex (ModuleCat R) ℤ) (s : ℤ)

def _root_.WeilConjectures.CurveTrace.shiftedModuleXEquiv (q : ℤ) : (C⟦s⟧).X q ≃ₗ[R] C.X (q + s) :=
  (CochainComplex.shiftFunctorObjXIso C s q (q + s) rfl).toLinearEquiv

theorem _root_.WeilConjectures.CurveTrace.shiftedComplex_finite [∀ q, Module.Finite R (C.X q)] (q : ℤ) :
    Module.Finite R ((C⟦s⟧).X q) :=
  Module.Finite.equiv (WeilConjectures.CurveTrace.shiftedModuleXEquiv C s q).symm

theorem _root_.WeilConjectures.CurveTrace.shiftedComplex_projective [∀ q, Module.Projective R (C.X q)] (q : ℤ) :
    Module.Projective R ((C⟦s⟧).X q) :=
  Module.Projective.of_equiv (WeilConjectures.CurveTrace.shiftedModuleXEquiv C s q).symm

end WeilConjectures.CurveTrace

end


