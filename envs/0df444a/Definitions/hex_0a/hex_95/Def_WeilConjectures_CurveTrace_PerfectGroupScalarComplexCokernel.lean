-- Prove2me | Definitions.hex_0a.hex_95.Def_WeilConjectures_CurveTrace_PerfectGroupScalarComplexCokernel
-- name    : WeilConjectures_CurveTrace_PerfectGroupScalarComplexCokernel
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:59:43.512614+00:00
-- url     : https://prove2.me/theorems/0a951c88-78fb-5a31-9645-abc77954306d
-- title:
--   For $m\mid n$ and a complex $K$ of $(\mathbb Z/n)[G]$-modules, the cokernel of multiplication by $m$ on its abelian complex is isomorphic to that of its extension of scalars to $(\mathbb Z/m)[G]$
-- statement:
--   Let $m$ divide $n$, $G$ a monoid, and $K$ a complex of $(\mathbb Z/n)[G]$-modules, of an arbitrary shape. Write $K_{\mathrm{ab}}$ for its underlying complex of abelian groups, and $K_m$ for the complex of abelian groups underlying its termwise extension of scalars to $(\mathbb Z/m)[G]$ (`GroupScalarChange.extendScalars` along the reduction $\mathbb Z/n\to\mathbb Z/m$).
--
--   - `GroupScalarChange.coefficientComplex`: $K$ as a complex of $\mathbb Z/n$-modules, forgetting the action of $G$ (an abbreviation).
--   - `GroupScalarChange.sourceComplexUnderlyingIso`: the isomorphism between $K_{\mathrm{ab}}$ and the complex of abelian groups underlying `coefficientComplex`.
--   - `GroupScalarChange.targetComplexUnderlyingIso`: the isomorphism between $K_m$ and the complex of abelian groups underlying the termwise extension of scalars to $\mathbb Z/m$ of `coefficientComplex`.
--   - `GroupScalarChange.groupScalarComplexCokernelIso`: the isomorphism between the cokernel of multiplication by $m$ on $K_{\mathrm{ab}}$ and $K_m$, obtained from `zmodScalarComplexCokernelIso` through the two previous isomorphisms.
--   - `GroupScalarChange.groupScalarComplexUnit`: the morphism $K_{\mathrm{ab}}\to K_m$ obtained from `zmodScalarComplexUnit` through the same isomorphisms.
--   - `GroupScalarChange.groupScalarComplexCokernelIso_projection`: the projection to the cokernel followed by `groupScalarComplexCokernelIso` is `groupScalarComplexUnit`.
--
--   **Formalization Note.** $G$ is in `Type`, modules in universe $1$; the index type and shape of the complex are arbitrary; $G$ is only a monoid. In the compiled signatures, some hypotheses declared as variables in the file are absent: `(h : m ∣ n)` is not a hypothesis of `coefficientComplex`, `sourceComplexUnderlyingIso`.
-- source:
--   Auxiliary statement of this formalization (standard algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Algebra.Module.ZMod
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Functor.TypeValuedFlat
import Mathlib.CategoryTheory.Limits.Elements
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.Point.Comap
import Mathlib.CategoryTheory.Sites.Point.Conservative
import Mathlib.CategoryTheory.Sites.PreservesLimits
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.Torsion
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RepresentationTheory.Rep.Iso
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.QuotSMulTop
import Definitions.hex_bc.hex_a2.Def_WeilConjectures_CurveTrace_PerfectGroupScalarChange
import Definitions.hex_a0.hex_48.Def_WeilConjectures_CurveTrace_PerfectGroupScalarComplex
import Definitions.hex_2a.hex_14.Def_WeilConjectures_CurveTrace_PerfectGroupScalarUnderlying
import Definitions.hex_ea.hex_f1.Def_WeilConjectures_CurveTrace_PerfectZModScalarComplexCokernel
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace WeilConjectures.CurveTrace.GroupScalarChange

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {m n : ℕ} (h : m ∣ n) (G : Type) [Monoid G]
  {I : Type*} {c : ComplexShape I}
  (K : HomologicalComplex (ModuleCat.{1} (MonoidAlgebra (ZMod n) G)) c)

abbrev _root_.WeilConjectures.CurveTrace.GroupScalarChange.coefficientComplex := ((WeilConjectures.CurveTrace.GroupScalarChange.coefficientModuleFunctor (ZMod n) G).mapHomologicalComplex c).obj K

def _root_.WeilConjectures.CurveTrace.GroupScalarChange.sourceComplexUnderlyingIso :
    ((forget₂ (ModuleCat.{1} (MonoidAlgebra (ZMod n) G)) Ab.{1}).mapHomologicalComplex c).obj K ≅
      ((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex c).obj (WeilConjectures.CurveTrace.GroupScalarChange.coefficientComplex G K) :=
  (NatIso.mapHomologicalComplex (WeilConjectures.CurveTrace.GroupScalarChange.moduleUnderlyingIso (ZMod n) G) c).app K

def _root_.WeilConjectures.CurveTrace.GroupScalarChange.targetComplexUnderlyingIso :
    ((WeilConjectures.CurveTrace.GroupScalarChange.extendScalars (ZMod n) (ZMod m) G (ZMod.castHom h (ZMod m)) ⋙
      forget₂ (ModuleCat.{1} (MonoidAlgebra (ZMod m) G)) Ab.{1}).mapHomologicalComplex c).obj K ≅
    ((ModuleCat.extendScalars (ZMod.castHom h (ZMod m)) ⋙
      forget₂ (ModuleCat.{1} (ZMod m)) Ab.{1}).mapHomologicalComplex c).obj (WeilConjectures.CurveTrace.GroupScalarChange.coefficientComplex G K) :=
  (NatIso.mapHomologicalComplex (WeilConjectures.CurveTrace.GroupScalarChange.extendUnderlyingIso (ZMod n) G (ZMod m)
    (ZMod.castHom h (ZMod m))) c).app K

def _root_.WeilConjectures.CurveTrace.GroupScalarChange.groupScalarComplexCokernelIso :
    cokernel (m • 𝟙 (((forget₂ (ModuleCat.{1} (MonoidAlgebra (ZMod n) G)) Ab.{1}).mapHomologicalComplex c).obj K)) ≅
      ((WeilConjectures.CurveTrace.GroupScalarChange.extendScalars (ZMod n) (ZMod m) G (ZMod.castHom h (ZMod m)) ⋙
        forget₂ (ModuleCat.{1} (MonoidAlgebra (ZMod m) G)) Ab.{1}).mapHomologicalComplex c).obj K :=
  cokernel.mapIso _ _ (WeilConjectures.CurveTrace.GroupScalarChange.sourceComplexUnderlyingIso G K) (WeilConjectures.CurveTrace.GroupScalarChange.sourceComplexUnderlyingIso G K) (by
      simp only [Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp, Category.comp_id]) ≪≫
    WeilConjectures.CurveTrace.zmodScalarComplexCokernelIso h (WeilConjectures.CurveTrace.GroupScalarChange.coefficientComplex G K) ≪≫ (WeilConjectures.CurveTrace.GroupScalarChange.targetComplexUnderlyingIso h G K).symm

def _root_.WeilConjectures.CurveTrace.GroupScalarChange.groupScalarComplexUnit :
    ((forget₂ (ModuleCat.{1} (MonoidAlgebra (ZMod n) G)) Ab.{1}).mapHomologicalComplex c).obj K ⟶
      ((WeilConjectures.CurveTrace.GroupScalarChange.extendScalars (ZMod n) (ZMod m) G (ZMod.castHom h (ZMod m)) ⋙
        forget₂ (ModuleCat.{1} (MonoidAlgebra (ZMod m) G)) Ab.{1}).mapHomologicalComplex c).obj K :=
  (WeilConjectures.CurveTrace.GroupScalarChange.sourceComplexUnderlyingIso G K).hom ≫ WeilConjectures.CurveTrace.zmodScalarComplexUnit h (WeilConjectures.CurveTrace.GroupScalarChange.coefficientComplex G K) ≫
    (WeilConjectures.CurveTrace.GroupScalarChange.targetComplexUnderlyingIso h G K).inv

theorem _root_.WeilConjectures.CurveTrace.GroupScalarChange.groupScalarComplexCokernelIso_projection :
    cokernel.π (m • 𝟙 (((forget₂ (ModuleCat.{1} (MonoidAlgebra (ZMod n) G)) Ab.{1}).mapHomologicalComplex c).obj K)) ≫
      (WeilConjectures.CurveTrace.GroupScalarChange.groupScalarComplexCokernelIso h G K).hom = WeilConjectures.CurveTrace.GroupScalarChange.groupScalarComplexUnit h G K := by
  simp only [WeilConjectures.CurveTrace.GroupScalarChange.groupScalarComplexCokernelIso, WeilConjectures.CurveTrace.GroupScalarChange.groupScalarComplexUnit, Iso.trans_hom,
    Iso.symm_hom, Category.assoc, cokernel.mapIso_hom, cokernel.π_desc_assoc]
  rw [← Category.assoc (cokernel.π _) (WeilConjectures.CurveTrace.zmodScalarComplexCokernelIso h (WeilConjectures.CurveTrace.GroupScalarChange.coefficientComplex G K)).hom,
    WeilConjectures.CurveTrace.zmodScalarComplexCokernelIso_projection]

end WeilConjectures.CurveTrace.GroupScalarChange

end


