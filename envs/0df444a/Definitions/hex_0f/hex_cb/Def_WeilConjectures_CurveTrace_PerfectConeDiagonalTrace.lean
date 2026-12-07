-- Prove2me | Definitions.hex_0f.hex_cb.Def_WeilConjectures_CurveTrace_PerfectConeDiagonalTrace
-- name    : WeilConjectures_CurveTrace_PerfectConeDiagonalTrace
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:07:29.226116+00:00
-- url     : https://prove2.me/theorems/0fcbc0dd-b138-54d8-91a4-457b14c00d25
-- title:
--   Local instances: the terms of the mapping cone of a map of complexes of finite projective modules are finite projective
-- statement:
--   Let $R$ be a ring and $f\colon K\to L$ a morphism of cochain complexes of $R$-modules indexed by $\mathbb Z$ whose terms are finite projective.
--
--   The file contains two local instances and nothing else.
--
--   - `coneDiagonalTraceFinite`: every term of the mapping cone of $f$ is a finite $R$-module.
--   - `coneDiagonalTraceProjective`: every term of the mapping cone of $f$ is a projective $R$-module.
--
--   The file declares endomorphisms of $K$, $L$ and of the cone as variables but states nothing about them; it contains no trace formula.
--
--   **Formalization Note.** Both instances are `local` and restate theorems of the bundle on mapping cone terms.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Finiteness.Projective
import Definitions.hex_2b.hex_af.Def_WeilConjectures_CurveTrace_PerfectMappingConeTerms
set_option autoImplicit false

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CochainComplex HomologicalComplex

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {R : Type*} [Ring R] {K L : CochainComplex (ModuleCat R) ℤ}
  {f : K ⟶ L} {u : End (mappingCone f)} {a : End K} {b : End L}
  [∀ q, Module.Finite R (K.X q)] [∀ q, Module.Projective R (K.X q)]
  [∀ q, Module.Finite R (L.X q)] [∀ q, Module.Projective R (L.X q)]

local instance _root_.WeilConjectures.CurveTrace.coneDiagonalTraceFinite (q : ℤ) : Module.Finite R ((mappingCone f).X q) :=
  WeilConjectures.CurveTrace.mappingConeTerm_finite f q

local instance _root_.WeilConjectures.CurveTrace.coneDiagonalTraceProjective (q : ℤ) : Module.Projective R ((mappingCone f).X q) :=
  WeilConjectures.CurveTrace.mappingConeTerm_projective f q

end WeilConjectures.CurveTrace

end


