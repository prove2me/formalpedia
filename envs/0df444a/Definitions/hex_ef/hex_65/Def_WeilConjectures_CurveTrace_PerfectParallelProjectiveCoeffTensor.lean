-- Prove2me | Definitions.hex_ef.hex_65.Def_WeilConjectures_CurveTrace_PerfectParallelProjectiveCoeffTensor
-- name    : WeilConjectures_CurveTrace_PerfectParallelProjectiveCoeffTensor
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:08:01.213477+00:00
-- url     : https://prove2.me/theorems/ef6525d5-2bce-575b-90b6-db5dedfb9e69
-- title:
--   Functoriality of the tensor product of a complex of modules with a module, in both variables
-- statement:
--   Let $R$ be a commutative ring. For a cochain complex $C$ of $R$-modules indexed by $\mathbb Z$ and an $R$-module $N$, `tensorComplex` is the complex $C\otimes_RN$.
--
--   - `ProjectiveCoeff.map`: for a morphism of complexes $f\colon C\to D$ and a linear map $a\colon N\to P$, the morphism $f\otimes a\colon C\otimes_RN\to D\otimes_RP$; `map_f_hom` gives its components.
--   - `ProjectiveCoeff.map_id`, `ProjectiveCoeff.map_comp`: it sends identities to the identity and is compatible with composition in both variables.
--   - `ProjectiveCoeff.coefficientMap`: the special case $\mathrm{id}_C\otimes a$ (an abbreviation); `coefficientMap_comp` states its compatibility with composition.
--
--   **Formalization Note.** $R$ is in `Type` and modules in universe $1$.
-- source:
--   Auxiliary statement of this formalization (standard homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.TensorProduct.Finite
import Definitions.hex_e2.hex_b2.Def_WeilConjectures_CurveTrace_PerfectTensor
set_option autoImplicit false

noncomputable section

set_option autoImplicit false

open CategoryTheory HomologicalComplex

namespace WeilConjectures.CurveTrace.ProjectiveCoeff

variable {R : Type} [CommRing R]
  {N P Q : Type 1} [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
  {C D E : CochainComplex (ModuleCat.{1} R) ℤ}


def _root_.WeilConjectures.CurveTrace.ProjectiveCoeff.map (f : C ⟶ D) (a : N →ₗ[R] P) :
    WeilConjectures.CurveTrace.tensorComplex (N := N) C ⟶ WeilConjectures.CurveTrace.tensorComplex (N := P) D where
  f q := ModuleCat.ofHom (TensorProduct.map (f.f q).hom a)
  comm' i j _ := by
    apply ModuleCat.hom_ext
    simp only [ModuleCat.hom_comp, WeilConjectures.CurveTrace.tensorComplex, ModuleCat.hom_ofHom]
    rw [← TensorProduct.map_comp, ← TensorProduct.map_comp,
      LinearMap.id_comp, LinearMap.comp_id]
    congr 1
    exact congrArg ModuleCat.Hom.hom (f.comm i j)

@[simp] theorem _root_.WeilConjectures.CurveTrace.ProjectiveCoeff.map_f_hom (f : C ⟶ D) (a : N →ₗ[R] P) (q : ℤ) :
    ((WeilConjectures.CurveTrace.ProjectiveCoeff.map f a).f q).hom = TensorProduct.map (f.f q).hom a := rfl

@[simp] theorem _root_.WeilConjectures.CurveTrace.ProjectiveCoeff.map_id : WeilConjectures.CurveTrace.ProjectiveCoeff.map (𝟙 C) (LinearMap.id : N →ₗ[R] N) = 𝟙 _ := by
  ext q
  simp [WeilConjectures.CurveTrace.ProjectiveCoeff.map, TensorProduct.map_id]

@[simp] theorem _root_.WeilConjectures.CurveTrace.ProjectiveCoeff.map_comp (f : C ⟶ D) (g : D ⟶ E)
    (a : N →ₗ[R] P) (b : P →ₗ[R] Q) :
    WeilConjectures.CurveTrace.ProjectiveCoeff.map f a ≫ WeilConjectures.CurveTrace.ProjectiveCoeff.map g b = WeilConjectures.CurveTrace.ProjectiveCoeff.map (f ≫ g) (b.comp a) := by
  ext q
  simp only [comp_f, ModuleCat.hom_comp, WeilConjectures.CurveTrace.ProjectiveCoeff.map_f_hom, ← TensorProduct.map_comp]


abbrev _root_.WeilConjectures.CurveTrace.ProjectiveCoeff.coefficientMap (C : CochainComplex (ModuleCat.{1} R) ℤ) (a : N →ₗ[R] P) :=
  WeilConjectures.CurveTrace.ProjectiveCoeff.map (𝟙 C) a

@[simp] theorem _root_.WeilConjectures.CurveTrace.ProjectiveCoeff.coefficientMap_comp (C : CochainComplex (ModuleCat.{1} R) ℤ)
    (a : N →ₗ[R] P) (b : P →ₗ[R] Q) :
    WeilConjectures.CurveTrace.ProjectiveCoeff.coefficientMap C a ≫ WeilConjectures.CurveTrace.ProjectiveCoeff.coefficientMap C b = WeilConjectures.CurveTrace.ProjectiveCoeff.coefficientMap C (b.comp a) := by
  simp only [WeilConjectures.CurveTrace.ProjectiveCoeff.coefficientMap, WeilConjectures.CurveTrace.ProjectiveCoeff.map_comp, Category.id_comp]

end WeilConjectures.CurveTrace.ProjectiveCoeff

end


