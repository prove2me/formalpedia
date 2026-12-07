-- Prove2me | Definitions.hex_f3.hex_7a.Def_WeilConjectures_CurveTrace_PerfectGroupScalarComplexNaturality
-- name    : WeilConjectures_CurveTrace_PerfectGroupScalarComplexNaturality
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T10:30:26.005773+00:00
-- url     : https://prove2.me/theorems/f37a0cac-9529-5237-acc8-cb0a3fc60e7b
-- title:
--   For $m\mid n$, the map from a complex of $(\mathbb Z/n)[G]$-modules to its extension of scalars to $(\mathbb Z/m)[G]$, on underlying abelian groups, is natural in the complex
-- statement:
--   Let $m$ divide $n$ and $G$ be a monoid. `GroupScalarChange.extendScalars` is extension of scalars from $(\mathbb Z/n)[G]$-modules to $(\mathbb Z/m)[G]$-modules along the reduction, and `groupScalarUnitNat h G` is the natural transformation from a $(\mathbb Z/n)[G]$-module to its extension of scalars, on underlying abelian groups; for a complex $K$ of $(\mathbb Z/n)[G]$-modules, `groupScalarComplexUnit h G K` is the corresponding morphism of complexes of abelian groups.
--
--   The file contains one theorem.
--
--   - `GroupScalarChange.groupScalarComplexUnit_naturality`: for a morphism $a\colon K\to H$ of complexes of $(\mathbb Z/n)[G]$-modules of an arbitrary shape, `groupScalarComplexUnit h G K` followed by the morphism underlying the extension of scalars of $a$ equals the morphism underlying $a$ followed by `groupScalarComplexUnit h G H`.
--
--   **Formalization Note.** $G$ is in `Type`, modules in universe $1$; the index type and shape of the complexes are arbitrary; $G$ is only a monoid.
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
import Definitions.hex_0a.hex_95.Def_WeilConjectures_CurveTrace_PerfectGroupScalarComplexCokernel
import Definitions.hex_02.hex_2f.Def_WeilConjectures_CurveTrace_PerfectGroupScalarUnitNaturality
set_option autoImplicit false

noncomputable section

open CategoryTheory HomologicalComplex

namespace WeilConjectures.CurveTrace.GroupScalarChange

variable {m n : ℕ} (h : m ∣ n) (G : Type) [Monoid G]
  {I : Type*} {c : ComplexShape I}
  {K H : HomologicalComplex (ModuleCat.{1} (MonoidAlgebra (ZMod n) G)) c} (a : K ⟶ H)

theorem _root_.WeilConjectures.CurveTrace.GroupScalarChange.groupScalarComplexUnit_naturality :
    WeilConjectures.CurveTrace.GroupScalarChange.groupScalarComplexUnit h G K ≫
      ((WeilConjectures.CurveTrace.GroupScalarChange.extendScalars (ZMod n) (ZMod m) G (ZMod.castHom h (ZMod m)) ⋙
        forget₂ (ModuleCat.{1} (MonoidAlgebra (ZMod m) G)) Ab.{1}).mapHomologicalComplex c).map a =
    ((forget₂ (ModuleCat.{1} (MonoidAlgebra (ZMod n) G)) Ab.{1}).mapHomologicalComplex c).map a ≫
      WeilConjectures.CurveTrace.GroupScalarChange.groupScalarComplexUnit h G H := by
  simpa only [WeilConjectures.CurveTrace.GroupScalarChange.groupScalarUnitNat_complex] using
    ((NatTrans.mapHomologicalComplex (WeilConjectures.CurveTrace.GroupScalarChange.groupScalarUnitNat h G) c).naturality a).symm

end WeilConjectures.CurveTrace.GroupScalarChange

end


