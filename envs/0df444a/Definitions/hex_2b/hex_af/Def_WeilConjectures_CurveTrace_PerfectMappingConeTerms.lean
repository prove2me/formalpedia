-- Prove2me | Definitions.hex_2b.hex_af.Def_WeilConjectures_CurveTrace_PerfectMappingConeTerms
-- name    : WeilConjectures_CurveTrace_PerfectMappingConeTerms
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:06:31.477624+00:00
-- url     : https://prove2.me/theorems/2baf4e6a-a25b-57c0-8f2a-ba142eeae65a
-- title:
--   The terms of a mapping cone of complexes of modules, and their finiteness and projectivity
-- statement:
--   Let $R$ be a ring and $f\colon K\to L$ a morphism of cochain complexes of $R$-modules indexed by $\mathbb Z$.
--
--   - `mappingConeTermEquiv`: for every integer $q$, an $R$-linear isomorphism between the term of degree $q$ of the mapping cone of $f$ and the product $K^{q+1}\times L^q$.
--   - `mappingConeTerm_finite`: if all terms of $K$ and $L$ are finite $R$-modules, every term of the mapping cone is finite.
--   - `mappingConeTerm_projective`: if all terms of $K$ and $L$ are projective $R$-modules, every term of the mapping cone is projective.
--
--   **Formalization Note.** The mapping cone is Mathlib's `CochainComplex.mappingCone`; the ring $R$ need not be commutative.
-- source:
--   Auxiliary statement of this formalization (standard homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Finiteness.Projective
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits CochainComplex HomologicalComplex

namespace WeilConjectures.CurveTrace

variable {R : Type*} [Ring R] {K L : CochainComplex (ModuleCat R) ℤ} (f : K ⟶ L)

def _root_.WeilConjectures.CurveTrace.mappingConeTermEquiv (q : ℤ) :
    (mappingCone f).X q ≃ₗ[R] (K.X (q + 1) × L.X q) :=
  (homotopyCofiber.XIsoBiprod f q (q + 1) rfl ≪≫
    ModuleCat.biprodIsoProd (K.X (q + 1)) (L.X q)).toLinearEquiv

theorem _root_.WeilConjectures.CurveTrace.mappingConeTerm_finite [∀ q, Module.Finite R (K.X q)] [∀ q, Module.Finite R (L.X q)]
    (q : ℤ) : Module.Finite R ((mappingCone f).X q) :=
  Module.Finite.equiv (WeilConjectures.CurveTrace.mappingConeTermEquiv f q).symm

theorem _root_.WeilConjectures.CurveTrace.mappingConeTerm_projective [∀ q, Module.Projective R (K.X q)]
    [∀ q, Module.Projective R (L.X q)] (q : ℤ) :
    Module.Projective R ((mappingCone f).X q) :=
  Module.Projective.of_equiv (WeilConjectures.CurveTrace.mappingConeTermEquiv f q).symm

end WeilConjectures.CurveTrace

end


